//! Every compile certifies the program it accepts once (ADR 0045).

use goat::{Abi, EmbeddedLimits, HostInterface, HostKind, Profile, Target, check, compile};
use goat_checker::export::certifications;

fn certifies_once(path: &str, run: impl FnOnce()) {
    let before = certifications();
    run();
    assert_eq!(certifications() - before, 1, "{path}");
}

#[test]
fn every_target_certifies_once() {
    let host = HostInterface::of(HostKind::Turtle);
    let source = "forward(10)";
    for target in [
        Target::Wasm(Profile::Desktop),
        Target::Wasm(Profile::Embedded),
        Target::WasmThreads,
        Target::WasmPage,
        Target::Wamr,
        Target::Embedded(EmbeddedLimits::default()),
        Target::Live,
        Target::Pulley,
        Target::PulleyLive,
        Target::Llvm(Profile::Desktop),
        Target::LlvmEmbedded(EmbeddedLimits::default(), Abi::DEFAULT),
    ] {
        certifies_once(&format!("{target:?}"), || {
            compile(source, target, &host).unwrap();
        });
    }
    let window = HostInterface::of(HostKind::Canvas);
    let bounce = include_str!("../../examples/canvas/bounce.goat");
    for target in [Target::Reloadable, Target::Live, Target::PulleyLive] {
        certifies_once(&format!("a window program, {target:?}"), || {
            compile(bounce, target, &window).unwrap();
        });
    }
    certifies_once("check", || {
        check(source, &host).unwrap();
    });
}
