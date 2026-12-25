//! The table of types and rows a certificate carries: what the checker refuses, and that a type
//! is listed once however often it is written.

use goat_cert::syntax::*;
use goat_cert::table::{Id, Node};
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
