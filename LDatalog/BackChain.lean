/-
  Back-chaining tactic based on solve_by_elim
-/
import Lean
import Lean.Elab.Term
import Batteries.Lean.Meta.InstantiateMVars

open Lean Meta Elab.Tactic Meta.Tactic
open Lean Elab Command Lean.Meta Lean.Elab.Term
open Lean.Parser.Term Elab.Tactic Meta.Tactic
open Lean.Parser.Command
open Meta
open Std

def isFalseExpr(e: Expr): Bool :=
  match e with
  | Expr.const n _ => n.eqStr "False"
  | _ => false

partial def backChaining (ls: List (TermElabM Expr)): TacticM Unit := do
  let goal ← getMainGoal
  let _ ← goal.intros

  let simp ← `(tactic| simp)
  let cfg: SolveByElim.SolveByElimConfig := {}
  let _ ← SolveByElim.solveByElim cfg ls (λ _ ↦ ls.mapM id) [goal]
  goal.instantiateMVars
  let subgoals ← getUnsolvedGoals
  for g in subgoals do
    if ! (← g.isAssigned) then
      try
        let _ ← runTactic g simp
      finally
        setGoals [g]
        backChaining ls

elab "back_chaining" ts:ident*: tactic => do
  let es := ts.toList.map λ t: TSyntax `ident ↦ Term.elabTerm t none
  backChaining es
