//! Keystroke-to-spans latency of the goat highlighter on Pulley, the path the
//! Apple editor takes:
//!
//!   cargo run --release -p goat_apple --example highlight_bench
//!
//! Each iteration sends one text of about 5 KB, a character longer or shorter
//! than the last, and times the round trip: the call into the style engine, the
//! scan in `editor/highlight.goat` on the engine's thread, and the `spans`
//! message back through the delivery thread. Building the Swift attributes
//! comes after and is not measured here. The Rust lexer the engine uses instead
//! is timed through the same path.
//! The numbers are for a person to read; nothing asserts on them.

use goat_apple::{EditorBudgets, Highlighter, Sink, StyleEngine};
use serde_json::Value;
use std::fs;
use std::path::Path;
use std::sync::mpsc::{Receiver, Sender, channel};
use std::time::{Duration, Instant};

const SIZE: usize = 5120;
const WARMUP: usize = 30;
const SAMPLES: usize = 300;

struct Reports(Sender<Value>);

impl Sink for Reports {
    fn control(&mut self, json: &str) {
        let _ = self.0.send(serde_json::from_str(json).expect("JSON"));
    }
    fn frame(&mut self, _: &[u8]) {}
    fn closed(&mut self) {}
}

fn goat_files(folder: &Path) -> Vec<String> {
    let mut names: Vec<_> = fs::read_dir(folder)
        .expect("read examples")
        .filter_map(|entry| entry.ok().map(|entry| entry.path()))
        .filter(|path| path.extension().is_some_and(|ext| ext == "goat"))
        .collect();
    names.sort();
    names
        .iter()
        .filter_map(|path| fs::read_to_string(path).ok())
        .collect()
}

fn corpus(examples: &Path) -> String {
    let pieces: Vec<String> = goat_files(examples)
        .into_iter()
        .chain(goat_files(&examples.join("canvas")))
        .collect();
    let mut file = String::new();
    let mut i = 0;
    while file.len() < SIZE {
        file.push_str(&pieces[i % pieces.len()]);
        i += 1;
    }
    let cut = (0..=SIZE).rev().find(|&n| file.is_char_boundary(n));
    file.truncate(cut.unwrap_or(0));
    file
}

fn wait(reports: &Receiver<Value>, kind: &str) -> Value {
    loop {
        let report = reports
            .recv_timeout(Duration::from_secs(60))
            .expect("report");
        if report["type"] == kind {
            return report;
        }
        assert_ne!(report["type"], "failed", "{report}");
    }
}

fn summary(label: &str, samples: &mut [f64]) {
    samples.sort_by(f64::total_cmp);
    let at = |p: f64| samples[((p * samples.len() as f64) as usize).min(samples.len() - 1)];
    println!(
        "{label}: n={} p50={:.2}ms p95={:.2}ms max={:.2}ms",
        samples.len(),
        at(0.5),
        at(0.95),
        samples[samples.len() - 1]
    );
}

fn round_trips(file: &str, highlighter: Highlighter) -> Vec<f64> {
    let (sender, reports) = channel();
    let style =
        StyleEngine::with_highlighter(Reports(sender), EditorBudgets::default(), highlighter);
    wait(&reports, "ready");
    let mut samples = Vec::new();
    for i in 0..SAMPLES + WARMUP {
        let text = format!("{file}{}", if i % 2 == 0 { "x" } else { "" });
        let started = Instant::now();
        style.edited(i as u64, &text);
        let spans = wait(&reports, "spans");
        if i >= WARMUP {
            samples.push(started.elapsed().as_secs_f64() * 1000.0);
        }
        assert_eq!(spans["ticket"], i as u64);
    }
    samples
}

fn main() {
    let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../examples");
    let file = corpus(&examples);
    println!("file: {} bytes, {} lines", file.len(), file.lines().count());
    summary(
        "goat highlighter on Pulley",
        &mut round_trips(&file, Highlighter::Goat),
    );
    summary("Rust lexer", &mut round_trips(&file, Highlighter::Rust));
}
