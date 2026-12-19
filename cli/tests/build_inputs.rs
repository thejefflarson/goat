//! `build.rs` embeds `libgoat_native.a`; its watch list must cover every path
//! dependency of `goat_native`, or an edit there leaves a stale runtime.

use std::path::{Path, PathBuf};
use std::process::Command;

include!("../build_inputs.rs");

#[test]
fn watch_list_covers_every_goat_native_path_dependency() {
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    let out = Command::new(cargo)
        .args([
            "tree",
            "--package",
            "goat_native",
            "--edges",
            "normal,build",
            "--prefix",
            "none",
            "--format",
            "{p}",
        ])
        .output()
        .expect("run cargo tree");
    assert!(out.status.success(), "cargo tree failed");
    let root = Path::new("..").canonicalize().expect("workspace root");
    let tree = String::from_utf8(out.stdout).expect("utf8");
    let unwatched: Vec<&str> = tree
        .lines()
        .filter_map(|line| line.split_once(" (")?.1.split_once(')'))
        .filter_map(|(path, _)| Path::new(path).strip_prefix(&root).ok())
        .filter_map(|rel| rel.to_str())
        .filter(|rel| !rel.is_empty() && !WATCHED.contains(rel))
        .collect();
    assert!(
        unwatched.is_empty(),
        "add to WATCHED in cli/build_inputs.rs: {unwatched:?}"
    );
}

#[test]
fn dep_info_keeps_workspace_files_outside_the_target_dir() {
    let root = Path::new("/ws");
    let skip = Path::new("/ws/cli/out/native-target");
    let text = "/ws/cli/out/native-target/debug/libgoat_native.a: /ws/native/src/lib.rs /ws/my\\ dir/x.rs \\\n /ws/cli/out/native-target/debug/gen.rs /usr/lib/other.rs\n";
    assert_eq!(
        dep_info_paths(text, root, skip),
        [
            PathBuf::from("/ws/native/src/lib.rs"),
            PathBuf::from("/ws/my dir/x.rs")
        ]
    );
}
