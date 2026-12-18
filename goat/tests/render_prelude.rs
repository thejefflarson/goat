//! A diagnostic inside a host's prelude renders against that host's prelude text.

use goat::HostInterface;

#[test]
fn an_embedder_prelude_error_renders_its_own_declaration() {
    let host = HostInterface::new("tilt = program(x) do x + true done\n");
    let errors = goat::check("tilt(1)", &host).expect_err("the prelude does not check");
    let rendered = errors[0].render("tilt(1)", host.prelude());
    assert!(rendered.starts_with("in the prelude, 1:"), "{rendered}");
    assert!(
        rendered.contains("tilt = program(x) do x + true done"),
        "{rendered}"
    );
}
