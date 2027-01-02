//! Programs whose tasks fail (ADR 0050), shared by every suite that runs them.

/// An example as a suite that counts leftovers or runs as a board runs it: without the part
/// after "# A task can fail.", since what a failed task held stays allocated and a board stops.
pub fn without_failures(example: &str) -> &str {
    example
        .split_once("# A task can fail.")
        .map_or(example, |(before, _)| before)
}

/// `fail(why)` starts a task that stops with `why`, and `say(job)` prints what it answers.
pub const HELPERS: &str = "always = program() do true done
fail = program(why) do spawn(program() do if always() then trap(why) else 1 done done) done
say = program(job) do match job.receive() do Ok(n) then print(n) Err(why) then print(why) done done
";

/// Every way a task's failure is contained, each received where only one thread prints at a time.
const CONTAINED: &str = "job = fail(\"boom\");
say(job);
say(job);
print(job.try_receive());
say(fail(join_text(\"né \", \"boom\")));
print(spawn(program() do 1 // 0 done).receive());
part = program(xs) do [a, b] = xs; a + b done
print(spawn(program() do part([1]) done).receive());
say(fail(join_text(\"waiting for a message \", \"nobody can send\")));
say(fail(\"the program called itself too deeply\"));
one = fail(\"one\");
two = fail(\"two\");
say(two);
say(one);
waiter = spawn(program() do say(fail(\"inner\")); 7 done);
say(waiter);
handles = channel();
handles.send(fail(\"sent along\"));
reader = spawn(program() do say(handles.receive()); 8 done);
say(reader);
print(\"still running\")";

/// The program that fails in every contained way, what it prints where failures are contained,
/// and the words of its first failure, which stop it where they aren't.
pub fn contained() -> (String, &'static [&'static str], &'static str) {
    let printed = &[
        "boom",
        "boom",
        "Some(Err(\"boom\"))",
        "né boom",
        "Err(\"division by zero\")",
        "Err(\"this list has 1 item but the pattern takes 2\")",
        "waiting for a message nobody can send",
        "the program called itself too deeply",
        "two",
        "one",
        "inner",
        "7",
        "sent along",
        "8",
        "still running",
    ];
    (format!("{HELPERS}{CONTAINED}"), printed, "boom")
}

const WAITING: &str = "waiting for a message nobody can send";

/// Programs a task's failure stops on every host, and the words each stops with.
pub fn stopping() -> Vec<(String, &'static str)> {
    let with = |body: &str| format!("{HELPERS}{body}");
    vec![
        (
            with("spawn(program() do trap(\"boom\") done);\nprint(\"never held\")"),
            "boom",
        ),
        (
            with("job = fail(\"boom\");\nprint(\"never looked\")"),
            "boom",
        ),
        (
            with(
                "box = channel();\nbox.send(fail(\"left in a channel\"));\nprint(\"never taken\")",
            ),
            "left in a channel",
        ),
        (
            with(
                "outer = spawn(program() do
  inner = fail(\"inner\");
  say(fail(\"between\"));
  if always() then trap(\"outer\") else 0 done;
  say(inner);
  0
done);
say(outer)",
            ),
            "inner",
        ),
        (with("print(unwrap(fail(\"boom\").receive()))"), "boom"),
        (
            "print(change_together([1, 2], program(x) do 1 // 0 done))".to_string(),
            "division by zero",
        ),
        (
            with(
                "deep = program(n) do 1 + deep(n + 1) done
say(spawn(program() do deep(0) done));
print(\"unreached\")",
            ),
            "the program called itself too deeply",
        ),
        (
            with(
                "talk = channel();
say(spawn(program() do talk.receive() done));
print(\"unreached\")",
            ),
            WAITING,
        ),
        (
            with(
                "talk = bounded_channel(1);
say(spawn(program() do talk.send(1); talk.send(2); 1 done));
print(\"unreached\")",
            ),
            WAITING,
        ),
    ]
}
