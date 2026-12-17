//! The proof that `unify_plain` is most general (`UnifierMostGeneral`), split by lemma family.
//! `theorem` states it; `claim` and `class` define what a call must keep, `arms`, `records`,
//! `flag_pres`, `absent`, `maybes`, `mirror`, `settle` and `grow` prove it arm by arm, and
//! `rechoice` and `dead` prove the re-choice conclusion. `reading`, `images`, `premises`, `flags`
//! and `carries` are the facts about readings those proofs share, and `finished` and `agree`
//! relate readings of types the unifier made equal.

mod absent;
mod agree;
mod arms;
mod carries;
mod claim;
mod class;
mod dead;
mod finished;
mod flag_pres;
mod flags;
mod grow;
mod images;
mod maybes;
mod mirror;
mod premises;
mod reading;
mod rechoice;
mod records;
mod settle;
mod theorem;

pub use absent::*;
pub use agree::*;
pub use arms::*;
pub use carries::*;
pub use claim::*;
pub use class::*;
pub use dead::*;
pub use finished::*;
pub use flag_pres::*;
pub use flags::*;
pub use grow::*;
pub use images::*;
pub use maybes::*;
pub use mirror::*;
pub use premises::*;
pub use reading::*;
pub use rechoice::*;
pub use records::*;
pub use settle::*;
pub use theorem::*;

use super::*;
