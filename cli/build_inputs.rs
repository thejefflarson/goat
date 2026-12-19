// Shared by `build.rs` and `tests/build_inputs.rs` (via `include!`).

/// Everything the nested `goat_native` build reads that the first run, with no
/// dep-info yet, cannot discover: every path dependency and the directories of
/// the files it embeds.
pub const WATCHED: [&str; 14] = [
    "native",
    "llvm",
    "mir",
    "goat",
    "checker",
    "parser",
    "abi",
    "cert",
    "interface",
    "unify",
    "wasm",
    "prelude",
    "grammar",
    "hosts/apple/GoatKit",
];

/// The files a rustc dep-info (Makefile syntax) names that live under `root`
/// and outside `skip`.
pub fn dep_info_paths(
    dep_info: &str,
    root: &std::path::Path,
    skip: &std::path::Path,
) -> Vec<std::path::PathBuf> {
    let flat = dep_info.replace("\\\n", " ").replace("\\ ", "\u{0}");
    flat.split_whitespace()
        .filter(|word| !word.ends_with(':'))
        .map(|word| std::path::PathBuf::from(word.replace('\u{0}', " ")))
        .filter(|path| path.starts_with(root) && !path.starts_with(skip))
        .collect()
}
