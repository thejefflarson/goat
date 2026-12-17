//! An entry whose presence is settled absent is no part of a type, so the
//! type-size budget does not follow it. The loop cut leaves such an entry whose
//! field points back at its own row; counting it would never end.

use goat_testkit::turtle::check_with_prelude;

#[test]
fn a_cut_entry_that_loops_back_to_its_row_is_not_counted() {
    let source = "f = program(s, y, z) do\n {x0, ...rest} = s\n {a: {...y, k: rest}, b: {...z, j: rest}, c: {...z, j: {m: y}}}\ndone\nf";
    assert!(check_with_prelude("", source).is_ok());
}
