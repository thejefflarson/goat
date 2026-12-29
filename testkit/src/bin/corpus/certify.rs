use goat_testkit::corpus::check_under_a_host;
use std::collections::{BTreeMap, HashSet};

pub fn report(sources: &[String], samples: bool) {
    let (mut accepted, mut certified) = (0usize, 0usize);
    let mut failed: BTreeMap<String, (usize, String)> = BTreeMap::new();
    let mut seen = HashSet::new();
    for source in sources {
        if !seen.insert(source.as_str()) {
            continue;
        }
        let Some(verdict) = check_under_a_host(source) else {
            continue;
        };
        accepted += 1;
        match verdict {
            Ok(_) => certified += 1,
            Err(refused) => {
                let why = refused.labels.into_iter().map(|label| label.message);
                let entry = failed
                    .entry(why.collect())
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
