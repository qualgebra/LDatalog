# LDatalog
A Datalog Domain Specific Language (DSL) embedded in Lean.

```lean
import LDatalog

datalog {
  /-- The edges of a graph. -/
  relation edge(x : String, y : String).
  relation path(x : String, y : String).

  f1: edge("a", "b").
  f2: edge("b", "c").
  r1: path(x, y) :- edge(x, y).
  r2: path(x, z) :- path(x, y), edge(y, z).

  q0: path("a", "c")?
  q1: path("b", m?)?
}
```

* **Relations.** `relation R(x₁ : T₁, …).` declares `R : T₁ → … → Prop`, an inductive
  predicate with one constructor per fact or rule whose head is `R`, named by its label
  (`path.r1`, `edge.f1`; unlabelled clauses are named `clause1`, `clause2`, …).  So `R` is
  the *least* relation closed under its rules, as in Datalog: it has an induction
  principle, and what is not derivable can be refuted.  No axioms are added.
* **Rules.** The variables of a fact or rule (identifiers that do not resolve to anything)
  become implicit arguments of its constructor.  A premise is an atom `R(t₁, …)`, or a
  side condition `(p)` for any proposition `p`.  An argument that is the same variable in
  every head and every premise on `R` is promoted to a parameter of `R` by Lean.
  Relations that depend on later ones in the block are declared as a mutual inductive.
  Relations, facts and rules can have doc comments.
* **Queries.** `q: R(t₁, …)?` proves `R t₁ …` by backward chaining (`solve_by_elim`) over
  the facts and rules of all `datalog` blocks and the lemmas listed in `use l₁, … .`, and
  adds it as the theorem `q`.  An identifier ending in `?` is an unknown: the search
  solves it, and the theorem states the answer (`q1 : path "b" "c"`).  A query that
  cannot be derived is an error.
* **`back_chaining`** (`LDatalog.BackChain`) is the backward-chaining search as a tactic.

The library itself needs only Lean core; the examples use Mathlib.  Each file is a Lean
module.

## Building

* `lake build`: the library and the examples (`example1`: reachability, with a proof by
  induction that something is not reachable; `example2`: intersecting rectangles, with
  arithmetic side conditions; `example3`: derivatives, using Mathlib lemmas).
* `lake test`: the tests in `Test/`.
