use goat_interface::{HostInterface, HostKind};

#[test]
fn a_host_and_its_clones_share_one_lowered_prelude() {
    let host = HostInterface::of(HostKind::Turtle);
    let clone = host.clone();
    let first = host.lowered().expect("the prelude lowers");
    let again = clone.lowered().expect("the prelude lowers");
    assert!(std::ptr::eq(first, again));
}

#[test]
fn completing_through_the_hosts_lowered_prelude_finds_a_prelude_name() {
    let host = HostInterface::of(HostKind::Turtle);
    let lowered = host.lowered().expect("the prelude lowers");
    let found = goat_checker::query::complete(host.prelude(), lowered, "forw", 4).expect("a word");
    assert!(found.items.iter().any(|item| item.label == "forward"));
}
