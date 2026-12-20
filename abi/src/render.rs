//! How a diagnostic points at source: `line:col: message`, the line, and a
//! caret underline. The compiler's errors and a halted program's trap render
//! through here, so a native binary that carries no compiler reports a trap
//! the way `goat run` does.

use alloc::format;
use alloc::string::String;

/// `line:col: message`, then the line with a caret underline under
/// `start..end`. A range from a module's `goat.sites` section need not lie in
/// `source`; the output stays bounded either way.
pub fn snippet(source: &str, start: usize, end: usize, message: &str) -> String {
    let (start, end) = clamp_range(source, start, end);
    let (line, col, line_text) = locate(source, start);
    let caret_pad = " ".repeat(col.saturating_sub(1));
    let to_line_end = line_text
        .chars()
        .skip(col - 1)
        .map(char::len_utf8)
        .sum::<usize>();
    let caret = "^".repeat((end - start).min(to_line_end).max(1));
    format!("{line}:{col}: {message}\n  {line_text}\n  {caret_pad}{caret}")
}

/// How a halted program is reported: `trap: ` and the message, blamed on the
/// user's source range (byte offsets) when the trap came from code they wrote.
pub fn render_trap(source: &str, message: &str, site: Option<(usize, usize)>) -> String {
    match site {
        Some((start, end)) => format!("trap: {}", snippet(source, start, end, message)),
        None => format!("trap: {message}"),
    }
}

/// `start..end` made safe to slice `source` with: both ends inside it and on
/// character boundaries, and `end` no earlier than `start`.
fn clamp_range(source: &str, start: usize, end: usize) -> (usize, usize) {
    let boundary = |at: usize| {
        (0..=at.min(source.len()))
            .rev()
            .find(|&i| source.is_char_boundary(i))
            .unwrap_or(0)
    };
    let start = boundary(start);
    (start, boundary(end).max(start))
}

/// Map a byte offset, already clamped into `source`, to a 1-based line and
/// column and the text of that line.
fn locate(source: &str, offset: usize) -> (usize, usize, &str) {
    let mut line_start = 0;
    let mut line_no = 1;
    for (i, b) in source.bytes().enumerate() {
        if i >= offset {
            break;
        }
        if b == b'\n' {
            line_no += 1;
            line_start = i + 1;
        }
    }
    let line_end = source[line_start..]
        .find('\n')
        .map(|n| line_start + n)
        .unwrap_or(source.len());
    let col = source[line_start..offset].chars().count() + 1;
    (line_no, col, &source[line_start..line_end])
}

#[cfg(test)]
mod tests {
    use super::*;

    const SOURCE: &str = "let x = 1\nprint(\"héllo\")";

    #[test]
    fn clamping_lands_on_character_boundaries() {
        let mid_e_acute = SOURCE.find('é').unwrap() + 1;
        let (start, end) = clamp_range(SOURCE, mid_e_acute, mid_e_acute + 5);
        assert!(SOURCE.is_char_boundary(start) && SOURCE.is_char_boundary(end));
        assert_eq!(clamp_range(SOURCE, 7, 2), (7, 7));
        assert_eq!(
            clamp_range(SOURCE, usize::MAX, 0),
            (SOURCE.len(), SOURCE.len())
        );
    }
}
