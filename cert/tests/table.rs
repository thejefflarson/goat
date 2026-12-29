//! The table of types and rows a certificate carries: what the checker refuses, and that a type
//! is listed once however often it is written.

use goat_cert::env::Denv;
use goat_cert::syntax::*;
use goat_cert::table::{Id, Node, Table};
use goat_cert::{Cert, TreeCert, TreeDeriv, check};
use std::sync::Arc;

/// `(program(x) do x done)(1)`
fn identity_applied() -> Cert {
    TreeCert {
        host: vec![],
        exp: Exp::App(
            Box::new(Exp::Abs(Box::new(Exp::Bvar(0)))),
            Box::new(Exp::Num(1)),
        ),
        ty: Typ::Int,
        deriv: TreeDeriv::App(
            Box::new(TreeDeriv::Abs {
                x: 1,
                t1: Typ::Int,
                body: Box::new(TreeDeriv::Var {
                    cs: vec![],
                    cr: vec![],
                }),
            }),
            Box::new(TreeDeriv::Num(Typ::Int)),
        ),
    }
    .tabulate()
    .expect("the table has room")
}

fn number_of(cert: &Cert, wanted: &Node) -> Id {
    cert.nodes
        .iter()
        .position(|node| node == wanted)
        .expect("the node is listed") as Id
}

fn refusal(cert: &Cert) -> String {
    check(cert)
        .expect_err("the certificate is forged")
        .to_string()
}

#[test]
fn the_certificate_these_forgeries_start_from_verifies() {
    assert_eq!(check(&identity_applied()), Ok(()));
}

#[test]
fn a_root_past_the_table_is_refused() {
    let mut cert = identity_applied();
    cert.ty = cert.nodes.len() as Id;
    assert!(refusal(&cert).contains("names no listed type"));
}

#[test]
fn a_derivation_naming_a_number_past_the_table_is_refused() {
    let mut cert = identity_applied();
    let past = cert.nodes.len() as Id;
    match &mut cert.deriv {
        goat_cert::Deriv::App(_, argument) => **argument = goat_cert::Deriv::Num(past),
        _ => unreachable!(),
    }
    assert!(refusal(&cert).contains("names no listed type"));
}

#[test]
fn a_node_naming_itself_or_a_later_node_is_refused() {
    for ahead in [0, 1] {
        let mut cert = identity_applied();
        let here = cert.nodes.len() as Id;
        cert.nodes.push(Node::Mu(here + ahead));
        cert.nodes.push(Node::Int);
        assert!(refusal(&cert).contains("names no earlier node"));
    }
}

#[test]
fn a_node_naming_a_row_where_a_type_belongs_is_refused() {
    let mut cert = identity_applied();
    let row = cert.nodes.len() as Id;
    cert.nodes.push(Node::Empty);
    cert.nodes.push(Node::Mu(row));
    assert!(refusal(&cert).contains("names no earlier node"));
}

#[test]
fn a_row_at_the_root_is_refused() {
    let mut cert = identity_applied();
    cert.ty = cert.nodes.len() as Id;
    cert.nodes.push(Node::Empty);
    assert!(refusal(&cert).contains("names no listed type"));
}

#[test]
fn a_wrong_node_is_refused() {
    let mut cert = identity_applied();
    let int = number_of(&cert, &Node::Int);
    cert.nodes[int as usize] = Node::Bool;
    assert!(check(&cert).is_err());
}

#[test]
fn a_wrong_root_is_refused() {
    let mut cert = identity_applied();
    cert.ty = cert.nodes.len() as Id;
    cert.nodes.push(Node::Bool);
    assert!(refusal(&cert).contains("concludes another type"));
}

#[test]
fn equal_types_listed_twice_are_still_equal() {
    let mut cert = identity_applied();
    cert.ty = cert.nodes.len() as Id;
    cert.nodes.push(Node::Int);
    assert_eq!(check(&cert), Ok(()));
}

/// `T_n = (T_{n-1}) -> T_{n-1}`, whose written size doubles with each step.
fn doubled(steps: usize) -> Typ {
    (0..steps).fold(Typ::Int, |part, _| {
        let part = Arc::new(part);
        Typ::Arrow(Arc::clone(&part), part)
    })
}

#[test]
fn a_type_is_listed_once_however_often_it_is_written() {
    let steps = 60;
    let ty = doubled(steps);
    let cert = TreeCert {
        host: vec![],
        exp: Exp::Abs(Box::new(Exp::Bvar(0))),
        ty: Typ::arrow(ty.clone(), ty.clone()),
        deriv: TreeDeriv::Abs {
            x: 1,
            t1: ty,
            body: Box::new(TreeDeriv::Var {
                cs: vec![],
                cr: vec![],
            }),
        },
    }
    .tabulate()
    .expect("the table has room");
    assert_eq!(cert.nodes.len(), steps + 2);
    assert_eq!(check(&cert), Ok(()));
}

/// A group's row of `n` members, labels ascending, and for each member the row that has it first
/// and every other after it, the rows of the others sharing their rests.
struct Group {
    table: Table,
    row: Id,
    reordered: Vec<Id>,
}

const MEMBER: fn(u32) -> Node = Node::Var;

fn group(n: u32) -> Group {
    let mut table = Table::new();
    let empty = table.intern(Node::Empty).unwrap();
    let types: Vec<Id> = (0..n).map(|a| table.intern(MEMBER(a)).unwrap()).collect();
    let mut row = empty;
    for l in (0..n).rev() {
        row = table.intern(Node::Ext(l, types[l as usize], row)).unwrap();
    }
    let mut reordered = vec![empty; n as usize];
    leave_each_out(&mut table, &types, (0, n), empty, &mut reordered);
    let row = table.intern(Node::Record(row)).unwrap();
    Group {
        table,
        row,
        reordered,
    }
}

fn leave_each_out(
    table: &mut Table,
    types: &[Id],
    (lo, hi): (u32, u32),
    others: Id,
    out: &mut [Id],
) {
    let entry = |table: &mut Table, l: u32, rest| {
        table.intern(Node::Ext(l, types[l as usize], rest)).unwrap()
    };
    if hi - lo == 1 {
        let row = entry(table, lo, others);
        out[lo as usize] = table.intern(Node::Record(row)).unwrap();
        return;
    }
    let mid = (lo + hi) / 2;
    let without_left = (mid..hi).rev().fold(others, |r, l| entry(table, l, r));
    leave_each_out(table, types, (lo, mid), without_left, out);
    let without_right = (lo..mid).fold(others, |r, l| entry(table, l, r));
    leave_each_out(table, types, (mid, hi), without_right, out);
}

#[test]
fn rows_that_share_all_but_one_field_convert_without_listing_their_sorted_form() {
    let mut group = group(1000);
    let listed = group.table.nodes.len();
    for &member in &group.reordered {
        assert!(
            group
                .table
                .converts(&Denv::default(), group.row, member)
                .unwrap()
        );
    }
    assert_eq!(group.table.nodes.len(), listed);
    assert!(listed < 1000 * 20, "{listed} nodes");
}

#[test]
fn a_reordered_row_converts_only_with_the_same_fields() {
    let mut group = group(4);
    let table = &mut group.table;
    let empty = table.intern(Node::Empty).unwrap();
    let types: Vec<Id> = (0..5).map(|a| table.intern(MEMBER(a)).unwrap()).collect();
    let mut converts = |fields: &[(u32, u32)]| {
        let mut row = empty;
        for &(l, t) in fields.iter().rev() {
            row = table.intern(Node::Ext(l, types[t as usize], row)).unwrap();
        }
        let record = table.intern(Node::Record(row)).unwrap();
        table.converts(&Denv::default(), group.row, record).unwrap()
    };
    assert!(converts(&[(2, 2), (3, 3), (1, 1), (0, 0)]));
    assert!(converts(&[(1, 1), (3, 3), (0, 0), (2, 2)]));
    assert!(!converts(&[(2, 2), (3, 3), (1, 1), (0, 4)]));
    assert!(!converts(&[(2, 2), (3, 3), (1, 1)]));
    assert!(!converts(&[(2, 2), (3, 3), (1, 1), (0, 0), (4, 4)]));
    assert!(!converts(&[(2, 2), (3, 3), (1, 1), (1, 1)]));
    assert!(!converts(&[(0, 0), (0, 0), (1, 1), (2, 2), (3, 3)]));
}
