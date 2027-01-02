fn main() {
    println!("cargo:rerun-if-changed=src/leave.c");
    if std::env::var_os("CARGO_CFG_UNIX").is_some() {
        cc::Build::new()
            .file("src/leave.c")
            .warnings_into_errors(true)
            .compile("goat_task_leave");
    }
}
