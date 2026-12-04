// Copyright Bret Taylor

use std::ffi::OsStr;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Target {
    DarwinArm64,
    LinuxArm64,
    LinuxAmd64,
}

impl Target {
    pub(crate) const ALL: [Self; 3] = [Self::DarwinArm64, Self::LinuxArm64, Self::LinuxAmd64];

    pub(crate) fn parse(name: &OsStr) -> Option<Self> {
        Self::ALL.into_iter().find(|target| name == target.name())
    }

    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::DarwinArm64 => "aarch64-apple-darwin",
            Self::LinuxArm64 => "aarch64-unknown-linux-gnu",
            Self::LinuxAmd64 => "x86_64-unknown-linux-gnu",
        }
    }

    pub(crate) const fn lock_name(self, development: bool) -> &'static str {
        Self::DarwinArm64.legacy_lock_name(development)
    }

    pub(crate) const fn legacy_lock_name(self, development: bool) -> &'static str {
        match (self, development) {
            (Self::DarwinArm64, false) => "package.lock",
            (Self::DarwinArm64, true) => "package.dev.lock",
            (Self::LinuxArm64, false) => "package.aarch64-unknown-linux-gnu.lock",
            (Self::LinuxArm64, true) => "package.aarch64-unknown-linux-gnu.dev.lock",
            (Self::LinuxAmd64, false) => "package.x86_64-unknown-linux-gnu.lock",
            (Self::LinuxAmd64, true) => "package.x86_64-unknown-linux-gnu.dev.lock",
        }
    }

    pub(crate) const fn sources_lock_name(self) -> &'static str {
        Self::DarwinArm64.legacy_sources_lock_name()
    }

    pub(crate) const fn legacy_sources_lock_name(self) -> &'static str {
        match self {
            Self::DarwinArm64 => "package.sources.lock",
            Self::LinuxArm64 => "package.aarch64-unknown-linux-gnu.sources.lock",
            Self::LinuxAmd64 => "package.x86_64-unknown-linux-gnu.sources.lock",
        }
    }
}
