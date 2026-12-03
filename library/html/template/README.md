# HTML fragment templates

Insert UTF-8 data into application-authored HTML fragments. Each `{{}}` slot consumes the next supplied value span. Slots are allowed in ordinary HTML text or as the entire quoted value of `title` or `aria-label`. The fragment grammar admits a small set of elements and attributes. The application supplies the surrounding HTML and is responsible for element nesting. [HTML syntax](https://html.spec.whatwg.org/multipage/syntax.html#the-html-syntax)

```truss
function render_profile(name: &Slice<UInt8>, output: &mutable Slice<UInt8>) -> H.HtmlRenderResult
    imports H = HtmlTemplate effects { read(name), write(output) }
{
    let profile = "<section><h1 title='{{}}'>{{}}</h1></section>"
    let spans: [H.HtmlValueSpan; 2] = [
        H.HtmlValueSpan { start: 0, end: name.len },
        H.HtmlValueSpan { start: 0, end: name.len },
    ]
    H.render(&profile, 128, name, &spans, output)
}
```

## Contract guarantees

The byte-escaping contract proves the exact replacement of `&`, `<`, `>`, and both quotes. It preserves surrounding output. The render contract bounds its value spans and output. A successful render without substitutions copies the template exactly. Publish only the prefix reported by a successful render. A failure can leave a partial prefix.

The attribute lexer proves that it identifies a slot only between matching quotes immediately after an equals sign. Proofs of the exact interleaving of literals and substitutions and of the complete lexer grammar, including the identities of dynamic attributes, remain open.

[Contract](html_template.truss) · [Provider and admitted grammar](inline/inline_html_template.truss) · [Native and replay cases](package.tests)
