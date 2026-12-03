//! A run-once program's final value prints the way `print` shows it, whatever
//! its type, and a final `Unit` prints nothing extra.

use std::process::Command;

fn stdout_of(source: &str) -> String {
    let dir = tempfile::tempdir().expect("temp dir");
    let path = dir.path().join("p.goat");
    std::fs::write(&path, source).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_goat"))
        .args(["run", path.to_str().unwrap()])
        .output()
        .expect("run goat");
    assert!(
        out.status.success(),
        "{source}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap()
}

const VALUES: [(&str, &str); 6] = [
    ("{a: 1, b: true}", "{a: 1, b: true}\n"),
    ("[1, 2, 3]", "[1, 2, 3]\n"),
    ("\"hello\"", "hello\n"),
    ("Hit(2)", "Hit(2)\n"),
    ("program(x) do x done", "<function>\n"),
    ("{name: \"goat\", n: [1.5]}", "{n: [1.5], name: \"goat\"}\n"),
];

#[test]
fn a_final_value_prints_exactly_what_print_prints() {
    for (value, expected) in VALUES {
        let ending = format!("tag Hit(Number)\n{value}");
        assert_eq!(stdout_of(&ending), expected, "{value}");
        let printed = format!("tag Hit(Number)\nprint({value})");
        assert_eq!(stdout_of(&printed), expected, "{value}");
    }
}

#[test]
fn a_final_unit_prints_nothing_extra() {
    assert_eq!(stdout_of("print(1)"), "1\n");
    assert_eq!(stdout_of("for i in [1, 2] do print(i) done"), "1\n2\n");
}

#[test]
fn a_final_value_prints_after_earlier_output() {
    assert_eq!(stdout_of("print(1);\n[2]"), "1\n[2]\n");
}
