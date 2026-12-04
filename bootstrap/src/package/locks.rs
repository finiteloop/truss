// Copyright Bret Taylor

use std::{fmt::Write as _, fs, io, path::Path};

use crate::target::Target;

pub(super) const SEMANTIC_HEADER: &str = "truss-bootstrap-lock-v2";
const SEMANTIC_SET_HEADER: &str = "truss-bootstrap-lock-set-v1";
const SOURCE_HEADER: &str = "truss-package-sources-lock-v1";
const SOURCE_SET_HEADER: &str = "truss-package-sources-lock-set-v1";
const TARGET_COUNT: usize = Target::ALL.len();

type Sections = [Option<String>; TARGET_COUNT];

#[derive(Clone, Copy)]
enum Role {
    Semantic { development: bool },
    Source,
}

impl Role {
    fn name(self, target: Target, legacy: bool) -> &'static str {
        match (self, legacy) {
            (Self::Semantic { development }, false) => target.lock_name(development),
            (Self::Semantic { development }, true) => target.legacy_lock_name(development),
            (Self::Source, false) => target.sources_lock_name(),
            (Self::Source, true) => target.legacy_sources_lock_name(),
        }
    }

    fn raw_header(self) -> &'static str {
        match self {
            Self::Semantic { .. } => SEMANTIC_HEADER,
            Self::Source => SOURCE_HEADER,
        }
    }

    fn set_header(self) -> &'static str {
        match self {
            Self::Semantic { .. } => SEMANTIC_SET_HEADER,
            Self::Source => SOURCE_SET_HEADER,
        }
    }

    fn prefix(self, target: Target) -> String {
        let header = self.raw_header();
        match self {
            Self::Semantic { .. } => format!("{header}\ntarget {}\n", target.name()),
            Self::Source => format!("{header}\n"),
        }
    }

    fn body<'a>(self, input: &'a str, target: Target) -> Result<&'a str, String> {
        let body = input
            .strip_prefix(&self.prefix(target))
            .ok_or_else(|| format!("expected a compatible package lock for {}", target.name()))?;
        let expected_first_line = match self {
            Self::Semantic { .. } => "package ",
            Self::Source => "lock ",
        };
        if body.starts_with(expected_first_line)
            && body.ends_with('\n')
            && body.lines().all(|line| !line.is_empty())
            && !body.contains('\r')
        {
            return Ok(body);
        }
        Err(format!("invalid package lock body for {}", target.name()))
    }

    fn set_body<'a>(self, input: &'a str, target: Target) -> Result<&'a str, String> {
        let body = self.body(input, target)?;
        if matches!(self, Self::Semantic { .. })
            && !body
                .lines()
                .enumerate()
                .all(|(index, line)| semantic_row(line, index == 0))
        {
            return Err(format!(
                "invalid package lock set body for {}",
                target.name()
            ));
        }
        Ok(body)
    }

    fn decode(self, input: &str) -> Result<Sections, String> {
        let mut sections = Sections::default();
        let (header, rest) = input
            .split_once('\n')
            .ok_or("invalid package lock header")?;
        if header == self.raw_header() {
            let target = match self {
                Self::Semantic { .. } => rest
                    .split_once('\n')
                    .and_then(|(line, _)| line.strip_prefix("target "))
                    .and_then(|name| Target::parse(name.as_ref()))
                    .ok_or("invalid package lock target")?,
                // Raw source locks stored under this filename predate the
                // shared set and have always referred to Darwin.
                Self::Source => Target::DarwinArm64,
            };
            if matches!(self, Self::Source) {
                self.body(input, target)?;
            }
            sections[target as usize] = Some(input.to_owned());
            return Ok(sections);
        }
        if header != self.set_header() {
            return Err("unknown package lock format".into());
        }
        let malformed = "invalid package lock set";
        let (targets, body) = rest.split_once('\n').ok_or(malformed)?;
        let names = targets.strip_prefix("targets ").ok_or(malformed)?;
        let mut selected = Vec::new();
        for name in names.split(' ') {
            let target = Target::parse(name.as_ref()).ok_or(malformed)?;
            if selected
                .last()
                .is_some_and(|&last| last as usize >= target as usize)
            {
                return Err(malformed.into());
            }
            selected.push(target);
            sections[target as usize] = Some(self.prefix(target));
        }
        for row in body.strip_suffix('\n').ok_or(malformed)?.split('\n') {
            let (mask, line) = row.split_once(' ').ok_or(malformed)?;
            let [digit @ b'1'..=b'7'] = mask.as_bytes() else {
                return Err(malformed.into());
            };
            let mask = usize::from(*digit - b'0');
            if mask >= (1 << selected.len()) || line.is_empty() || line.contains('\r') {
                return Err(malformed.into());
            }
            for (bit, &target) in selected.iter().enumerate() {
                if mask & (1 << bit) != 0 {
                    let section = sections[target as usize].as_mut().expect("selected target");
                    writeln!(section, "{line}").expect("write to string");
                }
            }
        }
        for target in selected {
            self.set_body(
                sections[target as usize]
                    .as_deref()
                    .expect("selected target"),
                target,
            )?;
        }
        Ok(sections)
    }

    fn encode(self, sections: Sections) -> Result<String, String> {
        let selected: Vec<_> = Target::ALL
            .into_iter()
            .filter_map(|target| {
                sections[target as usize]
                    .as_deref()
                    .map(|section| (target, section))
            })
            .collect();
        if let [(target, section)] = selected.as_slice()
            && (matches!(self, Self::Semantic { .. }) || *target == Target::DarwinArm64)
        {
            return Ok((*section).to_owned());
        }

        let mut output = format!("{}\ntargets", self.set_header());
        let mut queues = Vec::new();
        for (target, section) in selected {
            write!(output, " {}", target.name()).expect("write to string");
            queues.push(self.set_body(section, target)?.lines().peekable());
        }
        output.push('\n');
        while let Some(head) = queues
            .iter_mut()
            .filter_map(|queue| queue.peek().copied())
            .min()
        {
            let mut mask = 0;
            for (bit, queue) in queues.iter_mut().enumerate() {
                if queue.peek() == Some(&head) {
                    mask |= 1 << bit;
                    queue.next();
                }
            }
            writeln!(output, "{mask} {head}").expect("write to string");
        }
        Ok(output)
    }

    fn read_current(self, root: &Path) -> Result<Sections, String> {
        let path = root.join(self.name(Target::DarwinArm64, false));
        let Some(input) = read_file(&path)? else {
            return Ok(Sections::default());
        };
        if matches!(self, Self::Semantic { .. }) && input.lines().next() == Some(super::NATIVE_LOCK)
        {
            return Ok(Sections::default());
        }
        self.decode(&input)
            .map_err(|error| format!("{}: {error}", path.display()))
    }

    fn read_legacy(self, root: &Path, target: Target) -> Result<Option<String>, String> {
        if target == Target::DarwinArm64 {
            return Ok(None);
        }
        let path = root.join(self.name(target, true));
        let Some(input) = read_file(&path)? else {
            return Ok(None);
        };
        if matches!(self, Self::Semantic { .. }) {
            let selected = self
                .decode(&input)
                .map_err(|error| format!("{}: {error}", path.display()))?;
            if selected[target as usize].as_deref() != Some(input.as_str()) {
                return Err(format!(
                    "{}: expected a compatible package lock for {}",
                    path.display(),
                    target.name()
                ));
            }
        } else {
            self.body(&input, target)
                .map_err(|error| format!("{}: {error}", path.display()))?;
        }
        Ok(Some(input))
    }

    fn read_optional(self, root: &Path, target: Target) -> Result<Option<String>, String> {
        match self.read_current(root)?[target as usize].take() {
            Some(section) => Ok(Some(section)),
            None => self.read_legacy(root, target),
        }
    }

    fn merge(self, root: &Path, target: Target, section: &str) -> Result<String, String> {
        let path = root.join(self.name(target, false));
        if matches!(self, Self::Semantic { development: false })
            && target != Target::DarwinArm64
            && read_file(&path)?
                .is_some_and(|input| input.lines().next() == Some(super::NATIVE_LOCK))
        {
            return Err(format!(
                "{} contains native realization pins; cannot add a Linux dependency graph",
                path.display()
            ));
        }
        self.body(section, target)?;
        let mut sections = self.read_current(root)?;
        sections[target as usize] = Some(section.to_owned());
        for other in Target::ALL {
            if sections[other as usize].is_none() {
                sections[other as usize] = self.read_legacy(root, other)?;
            }
        }
        self.encode(sections)
    }
}

fn semantic_row(line: &str, first: bool) -> bool {
    let fields: Vec<_> = line.split(' ').collect();
    if fields
        .iter()
        .any(|field| field.is_empty() || !field.bytes().all(|byte| byte.is_ascii_graphic()))
    {
        return false;
    }
    let digest = |word: &str| {
        word.len() == 64
            && word
                .bytes()
                .all(|byte| matches!(byte, b'0'..=b'9' | b'a'..=b'f'))
    };
    match (first, fields.as_slice()) {
        (true, ["package", _, manifest]) => digest(manifest),
        (false, ["proof", _, _, proof]) => digest(proof),
        (
            false,
            [
                "contract" | "provider" | "implemented-contract",
                _,
                _,
                _,
                manifest,
                source,
            ],
        )
        | (
            false,
            [
                "dependency",
                _,
                _,
                "contract" | "provider" | "implemented-contract",
                _,
                _,
                _,
                manifest,
                source,
            ],
        ) => digest(manifest) && digest(source),
        _ => false,
    }
}

pub(crate) fn read_optional(
    root: &Path,
    target: Target,
    development: bool,
) -> Result<Option<String>, String> {
    Role::Semantic { development }.read_optional(root, target)
}

pub(crate) fn read_required(
    root: &Path,
    target: Target,
    development: bool,
) -> Result<String, String> {
    read_optional(root, target, development)?.ok_or_else(|| {
        format!(
            "{}: missing package lock for {}",
            root.join(target.lock_name(development)).display(),
            target.name()
        )
    })
}

pub(crate) fn merged(
    root: &Path,
    target: Target,
    development: bool,
    section: &str,
) -> Result<String, String> {
    Role::Semantic { development }.merge(root, target, section)
}

pub(crate) fn read_source(root: &Path, target: Target) -> Result<Option<String>, String> {
    Role::Source.read_optional(root, target)
}

pub(crate) fn merged_sources(root: &Path, target: Target, section: &str) -> Result<String, String> {
    Role::Source.merge(root, target, section)
}

pub(crate) fn check_native_write(root: &Path) -> Result<(), String> {
    let sections = (Role::Semantic { development: false }).read_current(root)?;
    if sections[Target::LinuxArm64 as usize].is_some()
        || sections[Target::LinuxAmd64 as usize].is_some()
    {
        return Err("package.lock contains Linux dependency graphs; cannot replace it with native realization pins".into());
    }
    Ok(())
}

fn read_file(path: &Path) -> Result<Option<String>, String> {
    match fs::symlink_metadata(path) {
        Ok(meta) if meta.is_file() => fs::read_to_string(path)
            .map(Some)
            .map_err(|error| format!("{}: {error}", path.display())),
        Ok(_) => Err(format!("{}: expected a regular file", path.display())),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(error) => Err(format!("{}: {error}", path.display())),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native::Stage;

    fn graph(target: Target, package: &str, entries: &[&str]) -> String {
        let mut lock = format!(
            "{SEMANTIC_HEADER}\ntarget {}\npackage {package} {}\n",
            target.name(),
            "0".repeat(64)
        );
        for entry in entries {
            writeln!(lock, "proof {entry} 1.0.0 {}", "1".repeat(64)).unwrap();
        }
        lock
    }

    #[test]
    fn merges_legacy_sections_with_different_order_and_preserves_projection() {
        let scratch = Stage::near(&std::env::temp_dir().join("truss-lock-set-test")).unwrap();
        let root = scratch.path();
        let [darwin, arm, amd] = Target::ALL;
        let darwin_lock = graph(darwin, "common", &["a", "b"]);
        let arm_lock = graph(arm, "common", &["b", "a"]);
        let amd_lock = graph(amd, "amd", &["a", "b"]);
        fs::write(root.join(arm.lock_name(false)), &darwin_lock).unwrap();
        fs::write(root.join(arm.legacy_lock_name(false)), &arm_lock).unwrap();
        assert_eq!(read_required(root, arm, false).unwrap(), arm_lock);
        assert_eq!(read_optional(root, amd, false).unwrap(), None);

        let merged_lock = merged(root, amd, false, &amd_lock).unwrap();
        let masks = merged_lock
            .lines()
            .skip(2)
            .map(|line| line.split_once(' ').unwrap().0)
            .collect::<Vec<_>>();
        assert_eq!(masks, ["4", "3", "5", "7", "2"]);
        fs::write(root.join(amd.lock_name(false)), &merged_lock).unwrap();
        assert_eq!(read_required(root, darwin, false).unwrap(), darwin_lock);
        assert_eq!(read_required(root, arm, false).unwrap(), arm_lock);
        assert_eq!(read_required(root, amd, false).unwrap(), amd_lock);
        assert_eq!(merged(root, arm, false, &arm_lock).unwrap(), merged_lock);
        assert_eq!(read_optional(root, arm, true).unwrap(), None);
    }

    #[test]
    fn rejects_ambiguous_targets_and_invalid_masks_or_rows() {
        let role = Role::Semantic { development: false };
        let package = format!("package example {}", "0".repeat(64));
        let arm = Target::LinuxArm64.name();
        let amd = Target::LinuxAmd64.name();
        for input in [
            format!("targets {arm} {arm}\n1 {package}\n"),
            format!("targets {amd} {arm}\n3 {package}\n"),
            format!("targets {arm}\n3 {package}\n"),
            format!("targets {arm}\n01 {package}\n"),
            format!("targets {arm} {amd}\n1 {package}\n"),
            format!("targets {arm}\n1 {package}\n1 {package}\n"),
            format!("targets {arm}\n1 {package}\n1 proof id 1.0.0 bogus\n"),
        ] {
            assert!(
                role.decode(&format!("{SEMANTIC_SET_HEADER}\n{input}"))
                    .is_err(),
                "{input}"
            );
        }
    }

    #[test]
    fn native_realization_writes_preserve_linux_graphs() {
        let scratch = Stage::near(&std::env::temp_dir().join("truss-native-lock-test")).unwrap();
        let root = scratch.path();
        let [darwin, arm, _] = Target::ALL;
        let path = root.join(darwin.lock_name(false));
        let darwin_lock = graph(darwin, "native-test", &[]);
        let linux_lock = graph(arm, "native-test", &[]);
        fs::write(&path, &linux_lock).unwrap();
        assert!(check_native_write(root).is_err());
        let both = merged(root, darwin, false, &darwin_lock).unwrap();
        fs::write(&path, both).unwrap();
        assert!(check_native_write(root).is_err());

        fs::write(&path, &darwin_lock).unwrap();
        check_native_write(root).unwrap();
        let native = format!(
            "{}\nrealization example\n{darwin_lock}",
            super::super::NATIVE_LOCK
        );
        fs::write(&path, &native).unwrap();
        check_native_write(root).unwrap();
        assert!(merged(root, arm, false, &linux_lock).is_err());
        assert_eq!(
            merged(root, darwin, false, &darwin_lock).unwrap(),
            darwin_lock
        );
        assert_eq!(fs::read_to_string(&path).unwrap(), native);
    }
}
