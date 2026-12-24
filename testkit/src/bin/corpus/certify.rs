use goat_checker::export::{Failure, certify};
use goat_testkit::corpus::check_under_a_host;
use std::collections::{BTreeMap, HashSet};

fn reason(failure: &Failure) -> String {
    match failure {
        Failure::Gap(what) => format!("calculus gap: {what}"),
        Failure::Recursive(_) => "recursive type".to_string(),
        Failure::Internal(why) => format!("certificate gap: {why}"),
        Failure::Verify(e) => format!("unclassified: {} {}", e.rule, e.why),
    }
}

pub fn report(sources: &[String], samples: bool) {
    let (mut accepted, mut certified) = (0usize, 0usize);
    let mut failed: BTreeMap<String, (usize, String)> = BTreeMap::new();
    let mut seen = HashSet::new();
    for source in sources {
        if !seen.insert(source.as_str()) {
            continue;
        }
        let Some(checked) = check_under_a_host(source) else {
            continue;
        };
        accepted += 1;
        match certify(&checked) {
            Ok(()) => certified += 1,
            Err(failure) => {
                let entry = failed
                    .entry(reason(&failure))
                    .or_insert_with(|| (0, source.clone()));
                entry.0 += 1;
            }
        }
    }
    println!(
        "accepted {accepted}, certified {certified}, failed {}",
        accepted - certified
    );
    for (reason, (n, sample)) in &failed {
        println!("{n:>7}  {reason}");
        if samples {
            println!("{}", sample.trim_end());
            println!("---");
        }
    }
}
