// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An operator with its module before its first part, `a X.* b` (spec §2.4).

use super::modules::run_as;
use crate::session::Status;

const X: &str = "\
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

pub data B : Type 0 where
  tt : B
  ff : B

pub data L : Type 0 where
  infixr 5 ◌∷◌
  [] : L
  ◌∷◌ : ℕ → L → L

pub data C : Type 0 where
  infix 3 pr◌on◌
  pr◌on◌ : ℕ → ℕ → C

infixl 6 ◌+◌
abbrev pub ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc n + m = suc (n + m)

infixl 7 ◌*◌
abbrev pub ◌*◌ : ℕ → ℕ → ℕ
zero * m = zero
suc n * m = m + n * m

infix 1 if◌then◌else◌ if◌then◌
abbrev pub if◌then◌else◌ : {A : Type 0} → B → A → A → A
if tt then x else y = x
if ff then x else y = y

abbrev pub if◌then◌ : B → ℕ → ℕ
if tt then x = x
if ff then x = zero

abbrev pub ⟦◌⟧ : ℕ → ℕ
⟦ n ⟧ = suc n

infixl 9 ◌!
abbrev pub ◌! : ℕ → ℕ
n ! = suc n

infixr 5 ◌++◌
abbrev pub ◌++◌ : L → L → L
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

abbrev pub ◌&◌ : ℕ → ℕ → ℕ
◌&◌ a b = a

infixl 4 ◌both◌
abbrev pub ◌both◌ : ℕ → ℕ → ℕ
a both b = a

abbrev pub both : ℕ
both = zero

infixl 4 ◌%◌
abbrev ◌%◌ : ℕ → ℕ → ℕ
a % b = a
";

const FILES: [(&str, &str); 4] = [
    ("lib", "pub mod X\npub mod Ap\npub mod Re\npub mod Use\n"),
    ("lib.X", X),
    (
        "lib.Ap",
        "mod Ap (k : ℕ) where\nfrom lib.X use ℕ\n\ninfixl 6 ◌⊕◌\nabbrev pub ◌⊕◌ : ℕ → ℕ → ℕ\na ⊕ b = k\n",
    ),
    (
        "lib.Re",
        "from lib.X use zero\npub from lib.X use ◌*◌ as ◌⊗◌\npub use lib.X\npub from lib.Ap zero use ◌⊕◌\n",
    ),
];

const HEADER: &str = "use lib.X\nfrom lib.X use ℕ, B, L, zero, suc, tt\nuse lib.Re as R\n\n";

#[test]
fn it_is_read_by_the_fixity_of_its_row_in_terms_and_patterns() {
    let text = "\
a : (x y z : ℕ) → Path ℕ (x X.+ y X.* z) (X.◌+◌ x (X.◌*◌ y z))
a x y z = λ i. x X.+ y X.* z

b : (c : B) (then : ℕ) → Path ℕ (X.if c then (then) else zero) (X.if◌then◌else◌ c then zero)
b c then = λ i. X.if c then (then) else zero

c : (t : B) → Path ℕ (X.if t then zero) (X.if◌then◌ t zero)
c t = λ i. X.if t then zero

d : (n : ℕ) → Path ℕ (suc X.⟦ n X.! ⟧) (suc (suc (suc n)))
d n = λ i. suc (suc (suc n))

e : L → ℕ
e X.[] = zero
e (x X.∷ xs) = x

f : (x y : ℕ) → Path ℕ (x R.⊗ y lib.X.+ y package.lib.X.* x R.X.+ x) (X.◌+◌ (X.◌+◌ (X.◌*◌ x y) (X.◌*◌ y x)) x)
f x y = λ i. x X.* y X.+ y X.* x X.+ x

g : ℕ
g = X.both

h : (c : B) → ℕ
h c = X.if c then X.if c then zero else suc zero else (λ (else : ℕ). else) zero

m : X.C → ℕ
m (X.pr a on (on)) = on

n : ℕ
n = zero R.⊕ zero

k : (l : L) → ℕ
k l = elim l [ X.[] ↦ zero | x X.∷ xs ↦ x X.+ x ]
";
    let c = run_as(&FILES, "lib.Use", &format!("{HEADER}{text}"));
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    for d in &c.decls {
        assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
    }
}

#[test]
fn misuses_are_refused_in_words_that_name_the_part() {
    for (body, words) in [
        ("x X.& x", "fixity"),
        ("x X.% x", "has no `%`"),
        (
            "X.if tt X.then x X.else x",
            "takes no module, so write `then`",
        ),
        ("X.+ x", "an operand is missing before `X.+`"),
        (
            "X.if tt",
            "to continue `X.if◌then◌` / `X.if◌then◌else◌` begun here",
        ),
        ("X.if tt then (x else x)", "`else` is not in scope"),
        ("(x X.+◌) x", "has no `+◌`"),
        // a name of that spelling is meant as ever
        ("x X.both x", "applied to an argument"),
    ] {
        let c = run_as(
            &FILES,
            "lib.Use",
            &format!("{HEADER}f : ℕ → ℕ\nf x = {body}\n"),
        );
        let said = c.decls[0].errors[0].message.to_string();
        assert!(said.contains(words), "{body}: {said}");
    }
}

#[test]
fn behind_the_files_own_path_the_whole_name_is_asked_for() {
    let text = "infixl 5 ◌⊕◌\n◌⊕◌ : Type 0 → Type 0 → Type 0\na ⊕ b = a\n\nf : Type 0 → Type 0\nf a = a lib.Use.⊕ a\n";
    let said = run_as(&FILES, "lib.Use", text).decls[1].errors[0]
        .message
        .to_string();
    assert!(
        said.contains("`⊕` is a part of an operator such as `◌⊕◌`"),
        "{said}"
    );
}

/// The formatter's reading of a line costs the same below the header as in it, and beside many dotted names.
#[test]
fn the_formatter_reads_a_long_line_once() {
    let names = |lead: &str, between| {
        Vec::from_iter((0..30_000).map(|k| format!("{lead}f{k}"))).join(between)
    };
    let line = format!("from q.M z use {}\n", names("", ", "));
    let took = |text: String| {
        let watch = super::OnCpu::start();
        let (stack, resolve) = (
            antt_terms::StackBudget::UNLIMITED,
            &mut crate::session::NoModules,
        );
        let read =
            crate::session::operators::brought("U", &text, resolve, Default::default(), stack);
        read.expect("it spells no operator");
        watch.elapsed()
    };
    let dotted = format!("y = {}\n", names("a.", " "));
    let apart = took(format!("{line}x = z\n")) + took(dotted.clone());
    for text in [format!("x = z\n{line}"), format!("{line}{dotted}")] {
        let time = took(text);
        assert!(time < 4 * apart, "{time:?} against {apart:?}");
    }
}

/// `M` is a module with an operator, `T.M` a type with a constructor of the same name, and `P` passes both names on. In front of
/// its arguments `M.◌+◌` is then the constructor, so between them `M.+` must not be the module's operator, however the path comes
/// to the two (soundness record, row E269).
#[test]
fn a_member_and_a_modules_operator_are_not_told_apart_by_position() {
    const M: &str = "from lib.N use N\n\ninfixl 6 ◌+◌\nabbrev pub ◌+◌ : N → N → N\na + b = a\n";
    let files = [
        (
            "lib",
            "pub mod N\npub mod M\npub mod T\npub mod P\npub mod Q\npub mod Two\npub mod Use\n",
        ),
        ("lib.N", "pub data N : Type 0 where\n  z : N\n  s : N → N\n"),
        ("lib.M", M),
        (
            "lib.T",
            "from lib.N use N\n\npub data M : Type 0 where\n  infixl 6 ◌+◌\n  ◌+◌ : N → N → M\n",
        ),
        ("lib.P", "pub use lib.M\npub from lib.T use M\n"),
        ("lib.Q", "pub use lib.P\n"),
        // two types in one module with a constructor of one spelling: between the arguments the expected type chooses
        (
            "lib.Two",
            "from lib.N use N\n\npub data Two : Type 0 where\n  infixl 6 ◌+◌\n  ◌+◌ : N → N → Two\n\n\
             pub data K : Type 0 where\n  ◌+◌ : N → N → K\n",
        ),
    ];
    let run = |header: &str, body: &str| {
        run_as(
            &files,
            "lib.Use",
            &format!("from lib.N use N\n{header}\n\n{body}"),
        )
    };
    let refused = |header: &str, body: &str| {
        let out = run(header, body);
        let said: Vec<String> = (out.decls.iter())
            .flat_map(|d| d.errors.iter())
            .map(|e| e.message.to_string())
            .collect();
        assert!(
            said.iter().any(|m| m.contains("is ambiguous: in front of")),
            "{header}: {said:?}"
        );
    };
    let f = |q: &str| format!("f : N → N → N\nf x y = x {q}.+ y\n");
    // the header gives the name to both
    refused("use lib.M\nfrom lib.T use M", &f("M"));
    // another module passes both on
    refused("use lib.P", &f("P.M"));
    refused("use lib.P as R", &f("R.M"));
    refused("use lib.P", &f("lib.P.M"));
    refused("use lib.P", &f("package.lib.P.M"));
    refused("use lib.Q", &f("Q.P.M"));
    refused("use lib.Q.P", &f("P.M"));
    // a named block of this file has the operator, beside the type
    let block = "mod M where\n  infixl 6 ◌+◌\n  abbrev pub ◌+◌ : N → N → N\n  a + b = a\n";
    refused("from lib.T use M", &format!("{block}{}", f("M")));
    let lines = "mod M where\n  pub from lib.M use ◌+◌\n";
    refused("from lib.T use M", &format!("{lines}{}", f("M")));
    // the member covers one of the module's operators of that spelling, though not the first
    refused(
        "from lib.Two use Two, K\nuse lib.Two",
        "f : N → N → K\nf x y = x Two.+ y\n",
    );
    // honest text: the member, the module's operator by its whole name or under another, and a path that brings one of the two
    let admitted = |header: &str, body: &str| {
        for d in &run(header, body).decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    };
    admitted(
        "use lib.P\nfrom lib.T use M as TM",
        "g : N → N → TM\ng x y = P.M.◌+◌ x y\n\nh : N → N → N\nh x y = x package.lib.M.+ y\n",
    );
    admitted("use lib.P.M", &f("M"));
    admitted("use lib.P.M as R", &f("R"));
}
