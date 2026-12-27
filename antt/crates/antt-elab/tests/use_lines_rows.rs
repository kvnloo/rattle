// Copyright 2026 Rattle contributors
// SPDX-License-Identifier: Apache-2.0

//! `use` lines that brought another thing than the text says: rows E190, R101, R111 and R131 of `docs/soundness-record.md`.

use antt_elab::project::{Library, Mount, Project};
use antt_elab::session::{CheckOptions, MemoryModules, check_library, check_modules};

/// The libraries of each case. `r` is checked; the others are what it mounts.
const LIBRARIES: [(&str, &[usize]); 5] = [
    ("r", &[1, 2, 3, 4]),
    ("base", &[]),
    ("lib", &[1]),
    ("ext", &[1]),
    ("plain", &[1]),
];

const BASE: &str = "pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev pub ◌≡◌ {a} : {A : Type a} → A → A → Type a
◌≡◌ {A = A} x y = Path A x y

abbrev pub refl {a} : {A : Type a} → {x : A} → x ≡ x
refl {x = x} = λ i. x

pub record Some : Type 0 where
  pub n : ℕ
";

/// What all cases share. `r.K` has a type `N` and a record `R`, `r.P` takes a term and has an `f` and a `g`, and
/// `lib.P` takes a term and has two libraries mounted below it:
/// `ext`, which takes a term, and `plain`, which takes none.
const SHARED: [(&str, &str); 8] = [
    ("base/Lib", BASE),
    ("lib/Lib", "pub mod P\n"),
    (
        "lib/P",
        "from base use ℕ\nmod P (j : ℕ) where\npub x : ℕ\nx = j\n",
    ),
    (
        "ext/Lib",
        "from base use ℕ, Some\nmod ext ⦃c : Some⦄ where\nunfoldable pub v : ℕ\nv = c.n\n",
    ),
    ("plain/Lib", "from base use ℕ, zero\npub w : ℕ\nw = zero\n"),
    (
        "r/K",
        "from base use ℕ\npub data N : Type 0 where\n  a : N\n  b : N\n\npub record R : Type 0 where\n  pub f : ℕ\n",
    ),
    (
        "r/P",
        "from base use ℕ, zero\nmod P (j : ℕ) where\nunfoldable pub g : ℕ\ng = zero\nunfoldable pub f : ℕ\nf = j\n",
    ),
    (
        "r/Q",
        "from base use ℕ\nmod Q (j : ℕ) where\npub record R : Type 0 where\n  pub f : ℕ\n",
    ),
];

/// All that is said against the library `r` with the module `r.A` of this text; empty if it is accepted.
fn refusals(name: &str, more: &[(&str, &str)], a: &str) -> String {
    let dir = std::env::temp_dir().join(format!("antt-use-lines-{name}-{}", std::process::id()));
    _ = std::fs::remove_dir_all(&dir);
    let mut files = SHARED.to_vec();
    files.extend_from_slice(more);
    files.push(("r/A", a));
    let children = files.iter().filter_map(|it| it.0.strip_prefix("r/"));
    let children = children.filter(|it| !it.contains('/'));
    let root = String::from_iter(children.map(|it| format!("pub mod {it}\n")));
    files.push(("r/Lib", &root));
    for (file, text) in &files {
        let at = dir.join(format!("{file}.antt"));
        std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
        std::fs::write(at, text).expect("written");
    }
    let libraries = LIBRARIES
        .iter()
        .map(|&(name, deps)| Library::of_files(name, dir.join(name), deps.to_vec()));
    let project = Project {
        file: dir.join("antt-project.json"),
        libraries: libraries.collect(),
        native_extensions: Vec::new(),
        axioms: Vec::new(),
        mounts: [(3, "lib.P.seen"), (4, "lib.P.plain")]
            .map(|(library, at)| Mount {
                by: 0,
                library,
                at: at.to_string(),
            })
            .into(),
        unread: Vec::new(),
    };
    let said = antt_terms::with_large_stack(move |stack| {
        let c = check_library(&project, 0, CheckOptions::on(stack)).expect("listed");
        let said = c.modules.iter().flat_map(|m| {
            let errors = m.decls.iter().flat_map(|d| &d.errors);
            m.stopped.iter().chain(errors)
        });
        let said = String::from_iter(said.map(|e| format!("{}\n", e.message)));
        match c.accepted() {
            true => String::new(),
            false => format!("refused: {said}"),
        }
    });
    _ = std::fs::remove_dir_all(&dir);
    said
}

/// Holds each case to its verdict: the words of a refusal, or `None` for a text that is accepted.
fn verdicts(cases: &[(&str, &str, Option<&str>)], more: &[(&str, &str)]) {
    let mut wrong = String::new();
    for &(name, a, wanted) in cases {
        let said = refusals(name, more, a);
        let right = match wanted {
            Some(words) => said.contains(words) && !said.contains("a bug in antt"),
            None => said.is_empty(),
        };
        if !right {
            wrong.push_str(&format!("{name}: {said}\n"));
        }
    }
    assert_eq!(wrong, "");
}

#[test]
fn a_line_through_a_types_name_brings_that_types_own_constructor() {
    let swapped = [("r/B", "pub from r.K use N, a as b, b as a\n")];
    let head = "from base use ◌≡◌, refl\nfrom r.K use N\n";
    let proof = |lines: &str, of: &str| {
        format!("from base use ◌≡◌, refl\n{lines}p : a ≡ r.K.N.{of}\np = refl\n")
    };
    let below = |lines: &str, of: &str| {
        format!("from base use ◌≡◌, refl\nmod _ where\n{lines}  p : a ≡ r.K.N.{of}\n  p = refl\n")
    };
    let one = proof("from r.B use N.a\n", "b");
    let two = proof("from r.B use N\nfrom N use a\n", "b");
    let body = below("  from r.B use N.a\n", "b");
    let body_two = below("  from r.B use N\n  from N use a\n", "b");
    verdicts(
        &[
            ("r101-header", &one, Some("`N`")),
            ("r101-two-lines", &two, Some("`a`")),
            ("r101-body", &body, Some("`N`")),
            ("r101-body-two-lines", &body_two, Some("`a`")),
        ],
        &swapped,
    );
    let other = [("r/B", "pub from r.K use N, a as x\n")];
    let renamed = format!("{head}from r.B use N.x\n");
    verdicts(&[("r101-renamed", &renamed, Some("`x`"))], &other);
    let honest = [("r/B", "pub from r.K use N, a, b, a as x\n")];
    let one = proof("from r.B use N.a\n", "a");
    let two = proof("from r.B use N\nfrom N use a\n", "a");
    let body = below("  from r.B use N.a\n", "a");
    let body_two = below("  from r.B use N\n  from N use a\n", "a");
    verdicts(
        &[
            ("r101-own-header", &one, None),
            ("r101-own-two-lines", &two, None),
            ("r101-own-body", &body, None),
            ("r101-own-body-two-lines", &body_two, None),
        ],
        &honest,
    );
}

#[test]
fn a_library_mounted_behind_an_applied_name_wants_its_terms() {
    let a = |lines: &str, t: &str| {
        format!(
            "from base use ℕ, suc, zero, Some, ◌≡◌, refl\nuse lib.P zero as Q\n{lines}\ninstance pub one : Some\none = record {{ n = suc zero }}\n\n{t}"
        )
    };
    let term = a("", "t : ℕ\nt = Q.seen.v\n");
    let from = a("from Q.seen use v\n", "t : ℕ\nt = v\n");
    let module = a("use Q.seen\n", "t : ℕ\nt = seen.v\n");
    let body = a("", "mod _ where\n  from Q.seen use v\n  t : ℕ\n  t = v\n");
    let given = a(
        "",
        "s : Some\ns = record { n = zero }\nfrom Q.seen ⦃c = s⦄ use v\np : v ≡ zero\nunfolding v s\np = refl\n",
    );
    // (a library that takes no terms is read behind the name as before)
    let none = a("", "t : ℕ\nt = Q.plain.w\n");
    let none_from = a("from Q.plain use w\n", "t : ℕ\nt = w\n");
    let none_module = a("use Q.plain\n", "t : ℕ\nt = plain.w\n");
    let none_body = a("", "mod _ where\n  from Q.plain use w\n  t : ℕ\n  t = w\n");
    let direct = "from base use ℕ, Some, zero\nfrom lib.P.seen use v\ninstance pub one : Some\none = record { n = zero }\nt : ℕ\nt = v\n";
    verdicts(
        &[
            ("r131-term", &term, Some("has parameters")),
            ("r131-from", &from, Some("has parameters")),
            ("r131-module", &module, Some("has parameters")),
            ("r131-body", &body, Some("has parameters")),
            ("r131-given", &given, None),
            ("r131-without-the-name", direct, None),
            ("r131-none-term", &none, None),
            ("r131-none-from", &none_from, None),
            ("r131-none-module", &none_module, None),
            ("r131-none-body", &none_body, None),
        ],
        &[],
    );
}

#[test]
fn a_record_and_an_applied_module_under_one_name_do_not_go_by_the_order() {
    let child = [(
        "r/A/C",
        "from base use ℕ, zero, suc\nunfoldable pub g : ℕ\ng = suc zero\n",
    )];
    let lines = ["from C use *\n", "from r.K use R\n", "use r.P zero as R\n"];
    let a = |order: &[usize], leaves: &str, more: &str| {
        let head = String::from_iter(order.iter().map(|&k| lines[k]));
        format!("pub mod C\nfrom base use ℕ, zero, ◌≡◌, refl\n{head}from R use {leaves}\n{more}")
    };
    let bare = "p : {x : R} → f x ≡ x.f\np = refl\nq : g ≡ zero\nunfolding g\nq = refl\n";
    for order in [[1, 2], [2, 1]] {
        for leaves in ["f, g", "g, f"] {
            let name = format!("e190-{}{}-{}", order[0], order[1], &leaves[..1]);
            verdicts(&[(&name, &a(&order, leaves, bare), None)], &child);
        }
    }
    // (with the glob, `g` meant the glob's `g` if `f` stood first, and was refused if `g` did)
    let taken = "t : ℕ\nt = g\n";
    for leaves in ["f, g", "g, f", "g"] {
        let name = format!("e190-glob-{}", leaves.replace([',', ' '], ""));
        verdicts(
            &[(&name, &a(&[0, 1, 2], leaves, taken), Some("`g`"))],
            &child,
        );
    }
    // (a type that a line which waits brings is still nearer than the module)
    let waits = "pub mod C\nfrom base use ℕ, zero\nuse r.Q zero as M\nfrom M use R\nuse r.P zero as R\nfrom R use f\nt : ℕ\nt = f\n";
    verdicts(&[("e190-type-waits", waits, Some("`f`"))], &child);
}

#[test]
fn a_globs_name_covers_no_library_below_the_header() {
    let more = [
        ("r/V", "pub use r.W as P\n"),
        (
            "r/W",
            "from base use ℕ, suc, zero\nunfoldable pub x : ℕ\nx = suc zero\n",
        ),
        ("r/H", "pub mod C\n"),
        ("r/H/C", "pub use r.V as lib\n"),
    ];
    let a = |rest: &str| format!("pub mod C\nfrom C use *\nfrom package.base use ℕ, zero\n{rest}");
    let child = [("r/A/C", "pub use r.V as lib\n")];
    let more = [&more[..], &child[..]].concat();
    let covered = a("mod _ where\n  from lib.P use x\n  t : ℕ\n  t = x\n");
    let behind = a("mod _ where\n  from package.lib.P zero use x\n  t : ℕ\n  t = x\n");
    let own = a(
        "mod lib where\n  pub t : ℕ\n  t = zero\nmod _ where\n  from lib use t\n  u : ℕ\n  u = t\n",
    );
    let term = a("t : ℕ\nt = lib.P.x\n");
    verdicts(
        &[
            ("r111-below", &covered, Some("the glob of `r.A.C`")),
            ("r111-behind-package", &behind, None),
            ("r111-own-block", &own, None),
            ("r111-in-a-term", &term, None),
        ],
        &more,
    );
}

#[test]
fn a_host_that_names_no_libraries_is_held_to_it_too() {
    let modules = |last: &str| {
        let a = format!("pub mod C\nfrom C use *\nfrom package.lib use N, z\n{last}");
        let all = [
            ("r.A", a),
            ("r.A.C", "pub use r.V as other\n".to_string()),
            ("r.V", "pub use r.W as P\n".to_string()),
            ("r.W", "from lib use N, z\npub x : N\nx = z\n".to_string()),
            ("lib", "pub data N : Type 0 where\n  z : N\n".to_string()),
            ("other", "pub mod P\n".to_string()),
            (
                "other.P",
                "from lib use N, z\npub x : N\nx = z\n".to_string(),
            ),
        ];
        all.map(|(m, text)| (m.to_string(), text))
    };
    let said = |last: &str| {
        let modules = modules(last);
        antt_terms::with_large_stack(move |stack| {
            let roots = ["r.A".to_string()];
            let mut files = MemoryModules(modules.into_iter().collect());
            let c = check_modules(&roots, &mut files, CheckOptions::on(stack)).expect("it opens");
            let said = c.modules.iter().flat_map(|m| {
                let errors = m.decls.iter().flat_map(|d| &d.errors);
                m.stopped.iter().chain(errors)
            });
            String::from_iter(said.map(|e| format!("{}\n", e.message)))
        })
    };
    let covered = said("mod _ where\n  from other.P use x\n  t : N\n  t = x\n");
    assert!(covered.contains("the glob of `r.A.C`"), "{covered}");
    let written = said("mod _ where\n  from package.other.P use x\n  t : N\n  t = x\n");
    assert!(written.is_empty(), "{written}");
}
