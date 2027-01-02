use goat::{HostInterface, Profile};

#[test]
fn an_interactive_program_exports_the_contract_and_no_main() {
    let ir = goat::compile(
        include_str!("../../examples/interactive.goat"),
        goat::Target::Llvm(Profile::Desktop),
        &HostInterface::of(goat::HostKind::Turtle),
    )
    .map(goat::Compiled::into_text)
    .unwrap();
    for export in [
        "@goat_attach",
        "@goat_setup",
        "@goat_update",
        "@goat_draw",
        "@goat_release_model",
        "@goat_shutdown",
        "@goat_free_static",
        "@goat_alloc",
        "@goat_event_Tick",
        "@goat_event_KeyDown",
        "@goat_subscriptions",
    ] {
        assert!(
            ir.contains(&format!("{export}(")) || ir.contains(&format!("{export} =")),
            "{export} in:\n{ir}"
        );
    }
    assert!(!ir.contains("@goat_main"), "{ir}");
    for retired in ["@goat_snapshot", "@goat_refresh", "@goat_reason_part"] {
        assert!(!ir.contains(retired), "{retired} in:\n{ir}");
    }
    assert!(
        ir.contains("@goat.frame_present"),
        "draw presents one frame"
    );
}

fn llvm(source: &str, host: goat::HostKind) -> String {
    goat::compile(
        source,
        goat::Target::Llvm(Profile::Desktop),
        &HostInterface::of(host),
    )
    .map(goat::Compiled::into_text)
    .unwrap()
}

#[test]
fn an_interactive_program_that_spawns_exports_the_entry_a_thread_runs_a_task_at() {
    let spawning = llvm(
        include_str!("../../examples/canvas/background.goat"),
        goat::HostKind::Canvas,
    );
    assert!(spawning.contains("@goat_task_main("), "{spawning}");
    let still = llvm(
        include_str!("../../examples/interactive.goat"),
        goat::HostKind::Turtle,
    );
    assert!(!still.contains("@goat_task_main("), "{still}");
}

#[test]
fn a_desktop_call_checks_the_stack_and_an_embedded_one_counts_depth() {
    let recursive = "f = program(n) do f(n) + 1 done\nf(1)";
    let host = HostInterface::new("");
    let desktop = goat::compile(recursive, goat::Target::Llvm(Profile::Desktop), &host)
        .map(goat::Compiled::into_text)
        .unwrap();
    assert!(desktop.contains("@llvm.frameaddress.p0"), "{desktop}");
    let embedded = goat::compile(recursive, goat::Target::Llvm(Profile::Embedded), &host)
        .map(goat::Compiled::into_text)
        .unwrap();
    assert!(!embedded.contains("frameaddress"), "{embedded}");
    assert!(embedded.contains("icmp ugt i32"), "{embedded}");
}
