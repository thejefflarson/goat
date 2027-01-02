//! "Did you mean": the one known name close enough to an unknown one to offer.

/// A name is only guessed from an edit when both spellings are at least this long,
/// so `x` is not offered for `y`.
const SHORTEST_GUESSED: usize = 3;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Closeness {
    OtherCase,
    OneEdit,
}

/// The closest of the candidates offered, or none when two are equally close,
/// so that the order they are offered in never shows.
pub(crate) struct Nearest<'a> {
    written: Vec<char>,
    best: Option<(Closeness, &'a str)>,
    tied: bool,
}

impl<'a> Nearest<'a> {
    pub(crate) fn to(written: &str) -> Nearest<'a> {
        Nearest {
            written: lowercase(written),
            best: None,
            tied: false,
        }
    }

    pub(crate) fn offer(&mut self, candidate: &'a str) {
        let Some(closeness) = self.closeness(candidate) else {
            return;
        };
        match self.best {
            Some((best, name)) if best == closeness => self.tied |= name != candidate,
            Some((best, _)) if best < closeness => {}
            _ => {
                self.best = Some((closeness, candidate));
                self.tied = false;
            }
        }
    }

    pub(crate) fn pick(self) -> Option<&'a str> {
        self.best.filter(|_| !self.tied).map(|(_, name)| name)
    }

    pub(crate) fn among(
        written: &str,
        candidates: impl Iterator<Item = &'a str>,
    ) -> Option<&'a str> {
        let mut nearest = Nearest::to(written);
        candidates.for_each(|candidate| nearest.offer(candidate));
        nearest.pick()
    }

    fn closeness(&self, candidate: &str) -> Option<Closeness> {
        let candidate = lowercase(candidate);
        if candidate == self.written {
            return Some(Closeness::OtherCase);
        }
        let long_enough = candidate.len().min(self.written.len()) >= SHORTEST_GUESSED;
        (long_enough
            && (within_one_edit(&candidate, &self.written)
                || one_swap_apart(&candidate, &self.written)))
        .then_some(Closeness::OneEdit)
    }
}

pub(crate) fn lowercase(name: &str) -> Vec<char> {
    name.chars().flat_map(char::to_lowercase).collect()
}

/// Whether `a` becomes `b` by swapping two neighbors: `imgae` for `image`.
fn one_swap_apart(a: &[char], b: &[char]) -> bool {
    a.len() == b.len()
        && a.iter().zip(b).position(|(x, y)| x != y).is_some_and(|i| {
            i + 1 < a.len() && a[i] == b[i + 1] && a[i + 1] == b[i] && a[i + 2..] == b[i + 2..]
        })
}

fn within_one_edit(a: &[char], b: &[char]) -> bool {
    if a.len().abs_diff(b.len()) > 1 {
        return false;
    }
    let common = a.iter().zip(b).take_while(|(x, y)| x == y).count();
    let (a, b) = (&a[common..], &b[common..]);
    match a.len().cmp(&b.len()) {
        std::cmp::Ordering::Equal => a.is_empty() || a[1..] == b[1..],
        std::cmp::Ordering::Greater => a[1..] == *b,
        std::cmp::Ordering::Less => *a == b[1..],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn nearest(written: &str, candidates: &[&'static str]) -> Option<&'static str> {
        Nearest::among(written, candidates.iter().copied())
    }

    #[test]
    fn one_edit_or_a_swap_is_close() {
        for written in ["forwad", "forwardd", "forwaed", "frowrad", "forwrad"] {
            let found = nearest(written, &["forward", "back"]);
            assert_eq!(found.is_some(), written != "frowrad", "{written}");
        }
        assert_eq!(nearest("nmae", &["name", "age"]), Some("name"));
    }

    #[test]
    fn two_equally_close_names_are_neither_offered_whatever_their_order() {
        assert_eq!(nearest("cat", &["car", "can"]), None);
        assert_eq!(nearest("cat", &["can", "car"]), None);
        assert_eq!(nearest("cat", &["car", "car"]), Some("car"));
    }

    #[test]
    fn another_case_beats_an_edit() {
        assert_eq!(
            nearest("Forward", &["forwards", "forward"]),
            Some("forward")
        );
        assert_eq!(
            nearest("Forward", &["forward", "forwards"]),
            Some("forward")
        );
    }

    #[test]
    fn short_names_are_not_guessed_from_an_edit() {
        assert_eq!(nearest("x", &["y"]), None);
        assert_eq!(nearest("ad", &["add"]), None);
        assert_eq!(nearest("add", &["ad"]), None);
        assert_eq!(nearest("X", &["x"]), Some("x"));
    }
}
