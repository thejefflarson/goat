use crate::generate::seeded_programs;
use crate::known::HANDWRITTEN;
use std::path::Path;

/// Every string literal of a Rust source: ordinary and raw, comments skipped.
fn string_literals(source: &str) -> Vec<String> {
    let bytes = source.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'/' if bytes.get(i + 1) == Some(&b'/') => {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
            }
            b'/' if bytes.get(i + 1) == Some(&b'*') => {
                i += 2;
                while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                    i += 1;
                }
                i += 2;
            }
            b'\'' => {
                // A character literal such as '"' or '\'', not a lifetime.
                if bytes.get(i + 2) == Some(&b'\'') {
                    i += 3;
                } else if bytes.get(i + 1) == Some(&b'\\') && bytes.get(i + 3) == Some(&b'\'') {
                    i += 4;
                } else {
                    i += 1;
                }
            }
            b'r' if matches!(bytes.get(i + 1), Some(b'"' | b'#'))
                && (i == 0 || !bytes[i - 1].is_ascii_alphanumeric() && bytes[i - 1] != b'_') =>
            {
                let mut j = i + 1;
                while bytes.get(j) == Some(&b'#') {
                    j += 1;
                }
                if bytes.get(j) != Some(&b'"') {
                    i += 1;
                    continue;
                }
                let hashes = j - (i + 1);
                let start = j + 1;
                let closing = format!("\"{}", "#".repeat(hashes));
                match source[start..].find(&closing) {
                    Some(len) => {
                        out.push(source[start..start + len].to_string());
                        i = start + len + closing.len();
                    }
                    None => break,
                }
            }
            b'"' => {
                let mut text = String::new();
                let mut j = i + 1;
                while j < bytes.len() && bytes[j] != b'"' {
                    if bytes[j] == b'\\' {
                        j += 1;
                        match bytes.get(j) {
                            Some(b'n') => text.push('\n'),
                            Some(b't') => text.push('\t'),
                            Some(b'"') => text.push('"'),
                            Some(b'\\') => text.push('\\'),
                            Some(b'\'') => text.push('\''),
                            Some(b'\n') => {
                                while matches!(bytes.get(j + 1), Some(b' ' | b'\t' | b'\n')) {
                                    j += 1;
                                }
                            }
                            _ => {}
                        }
                        j += 1;
                    } else {
                        let ch = source[j..].chars().next().unwrap();
                        text.push(ch);
                        j += ch.len_utf8();
                    }
                }
                out.push(text);
                i = j + 1;
            }
            _ => i += 1,
        }
    }
    out
}

fn rust_files(dir: &Path, out: &mut Vec<std::path::PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<_> = entries.flatten().map(|e| e.path()).collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            rust_files(&path, out);
        } else if path.extension().is_some_and(|e| e == "rs") {
            out.push(path);
        }
    }
}

fn markdown_blocks(text: &str) -> Vec<String> {
    let mut blocks = Vec::new();
    let mut current: Option<String> = None;
    for l in text.lines() {
        match (&mut current, l.trim_end()) {
            (None, "```goat") => current = Some(String::new()),
            (Some(_), "```") => blocks.extend(current.take()),
            (Some(block), _) => {
                block.push_str(l);
                block.push('\n');
            }
            _ => {}
        }
    }
    blocks
}

/// Every program the differential reads, with where each group of them ends.
pub fn collect(root: &Path) -> (Vec<String>, Vec<(&'static str, usize)>) {
    let mut sources: Vec<String> = Vec::new();

    let mut examples: Vec<_> = std::fs::read_dir(root.join("examples"))
        .expect("examples/")
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|e| e == "goat"))
        .collect();
    examples.sort();
    for path in examples {
        sources.push(std::fs::read_to_string(path).expect("an example"));
    }

    let mut origins = vec![("examples/", sources.len())];

    sources.extend(markdown_blocks(
        &std::fs::read_to_string(root.join("docs/llm.md")).expect("docs/llm.md"),
    ));
    origins.push(("docs/llm.md code blocks", sources.len()));

    let mut files = Vec::new();
    rust_files(&root.join("checker"), &mut files);
    rust_files(&root.join("parser"), &mut files);
    for path in files {
        if ["src/export.rs", "tests/certify.rs"]
            .iter()
            .any(|own| path.ends_with(own))
        {
            continue;
        }
        let text = std::fs::read_to_string(&path).expect("a Rust source");
        sources.extend(string_literals(&text));
    }

    origins.push((
        "string literals of checker/ and parser/ Rust",
        sources.len(),
    ));

    sources.extend(HANDWRITTEN.iter().map(|s| s.to_string()));
    origins.push(("handwritten corpus programs", sources.len()));

    sources.extend(seeded_programs());
    origins.push(("generated programs", sources.len()));
    (sources, origins)
}
