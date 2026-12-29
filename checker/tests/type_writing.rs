//! Writing a type out costs its whole size, which can be hundreds of times the size of the
//! parts it shares, so the checker writes one out only when something reads it. The work is
//! counted as bytes asked of the allocator, which does not depend on the machine's load.

use goat_testkit::turtle::check_with_prelude;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

struct Counting;

thread_local! {
    static ASKED: Cell<usize> = const { Cell::new(0) };
}

fn count(bytes: usize) {
    ASKED.with(|asked| asked.set(asked.get() + bytes));
}

// SAFETY: every call goes to `System` as it came; counting allocates nothing.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        count(layout.size());
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        count(size);
        unsafe { System.realloc(ptr, layout, size) }
    }
}

#[global_allocator]
static COUNTING: Counting = Counting;

const MIB: usize = 1024 * 1024;

fn asked_by(run: impl FnOnce()) -> usize {
    let before = ASKED.with(Cell::get);
    run();
    ASKED.with(Cell::get) - before
}

#[test]
fn a_refused_program_is_not_charged_for_writing_out_its_types() {
    let source = "f = program(b) do
c = {...b, twice: program(self, k) do self.x * k done, x: 7}
d = {...b, moved: program(self) do {...self, x: self.x + 1} done, peek: program(self) do self.x done}
c.moved().twice(2) + b.self().moved().x + d.moved().moved().twice(2)
done
f";
    let asked = asked_by(|| {
        let Err(errors) = check_with_prelude("", source) else {
            panic!("these types are too large to unify");
        };
        assert!(
            errors
                .iter()
                .all(|e| e.message.starts_with("program too complex")),
            "{errors:?}"
        );
    });
    assert!(asked <= 1400 * MIB, "{asked} bytes");
}

/// The program is refused for its last line, so no type is written out at the end, and what
/// each override costs is what checking the override takes.
#[test]
fn an_override_that_keeps_the_type_does_not_write_it_out_to_describe_it() {
    let methods: Vec<String> = (0..40)
        .map(|i| format!("m{i}: program(self) do self done"))
        .collect();
    let asked = |overrides: usize| {
        let spreads: Vec<String> = (0..overrides)
            .map(|i| format!("s{i} = {{...r, inner: r.inner}}"))
            .collect();
        let source = format!(
            "o = {{x: 1, {}}}\nr = {{inner: o}}\n{}\n1 + true",
            methods.join(", "),
            spreads.join("\n")
        );
        asked_by(|| {
            let errors = check_with_prelude("", &source).err().expect("refused");
            assert_eq!(errors.len(), 1, "{errors:?}");
        })
    };
    let per_override = (asked(60) - asked(10)) / 50;
    assert!(
        per_override <= 360_000,
        "{per_override} bytes for each override"
    );
}
