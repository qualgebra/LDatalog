import LDatalog

/-
  Tests for the `datalog` command.
-/

namespace test.basic

/-! ### Parameters, side conditions and doc comments -/

datalog {

/-- The numbers derivable from the axioms `M` by counting up. -/
relation Derivable(M : List Nat, n : Nat).

/-- An axiom is derivable. -/
ax: Derivable(M, n) :- (n ∈ M).
succ: Derivable(M, n + 1) :- Derivable(M, n).

use List.mem_cons_self.
q: Derivable([3], 5)?
}

-- `M` is the same variable everywhere: Lean promotes it to a parameter
/--
info: inductive test.basic.Derivable : List Nat → Nat → Prop
number of parameters: 1
constructors:
test.basic.Derivable.ax : ∀ {M : List Nat} {n : Nat}, n ∈ M → Derivable M n
test.basic.Derivable.succ : ∀ {M : List Nat} {n : Nat}, Derivable M n → Derivable M (n + 1)
-/
#guard_msgs in
#print Derivable

/--
info: theorem test.basic.q : Derivable [3] 5 :=
Derivable.succ (Derivable.succ (Derivable.ax List.mem_cons_self))
-/
#guard_msgs in
#print q

-- facts and rules are constructors, not axioms
/-- info: 'test.basic.q' does not depend on any axioms -/
#guard_msgs in
#print axioms q

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  unless (← findDocString? env ``Derivable).isSome && (← findDocString? env ``Derivable.ax).isSome do
    throwError "doc comments are lost"

-- the least relation: induction
theorem derivable_ge {M : List Nat} {n : Nat} (h : Derivable M n) : ∃ m ∈ M, m ≤ n := by
  induction h with
  | ax h => exact ⟨_, h, Nat.le_refl _⟩
  | succ _ ih => obtain ⟨m, hm, hle⟩ := ih; exact ⟨m, hm, Nat.le_succ_of_le hle⟩

/-! ### Mutually recursive relations -/

datalog {

relation Even(n : Nat).
relation Odd(n : Nat).

zero: Even(0).
evenSucc: Even(n + 1) :- Odd(n).
oddSucc: Odd(n + 1) :- Even(n).

q4: Even(4)?
}

/--
info: theorem test.basic.q4 : Even 4 :=
Even.evenSucc (Odd.oddSucc (Even.evenSucc (Odd.oddSucc Even.zero)))
-/
#guard_msgs in
#print q4

theorem not_odd_zero : ¬ Odd 0 := nofun

/-! ### Unknowns -/

datalog {

relation Edge(x : Nat, y : Nat).
e1: Edge(1, 2).
e2: Edge(2, 3).

qn: Edge(2, n?)?
}

/-- info: test.basic.qn : Edge 2 3 -/
#guard_msgs in
#check qn

/-! ### Errors -/

/-- error: datalog: Undeclared is not declared in this block (`relation Undeclared(…).`) -/
#guard_msgs in
datalog {
relation Known(n : Nat).
f: Undeclared(1).
}

end test.basic
