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

#print SolveByElim.SolveByElimConfig
partial def backChaining (ls: List (TermElabM Expr)): TacticM Unit := do
  -- let goal' ← getMainGoal
  -- let t ← getMainTarget
  -- let t' ← createMVars t
  -- let goalExpr ← mkFreshExprMVar t'
  -- let goalMV := goalExpr.mvarId!
  -- setGoals [goalMV]

  let goal ← getMainGoal
  let (fvs,mv) ← goal.intros

  logInfo m!"goal: {goal} {fvs.map FVarId.name} {mv}"
  --logInfo m!"lemmas: {ls.mapM id}"
  let simp ← `(tactic| simp)
  let cfg: SolveByElim.SolveByElimConfig := {}
    -- { proc := λ _ g ↦ do
    --     logInfo m!"trying to discharge {g}"
    --     let gs ← g.foldlM (λ (xs: List MVarId) x ↦ do
    --                           try
    --                             let (ys, _) ← Elab.runTactic x simp
    --                             pure (ys ++ xs)
    --                           catch _ => pure (x :: xs)
    --                       ) []
    --     logInfo m!"simp: {gs}"
    --     if gs.isEmpty then
    --       return some []
    --     else
    --       if (← gs.anyM λ g ↦ do
    --               let t ← g.getType
    --               let f := isFalseExpr t
    --               return f
    --          ) || g == gs
    --       then
    --         logInfo m!"found False"
    --         pure none
    --       else return gs
    -- }
     --(← runTactic g simp).1 }
  --let ⟨lemmas, ctx⟩ ← SolveByElim.mkAssumptionSet false false [] [] ls
  let mvs ← SolveByElim.solveByElim cfg ls (λ _ ↦ ls.mapM id) [goal]
  logInfo m!"returned mvars: {mvs}"
  goal.instantiateMVars
  let subgoals ← getUnsolvedGoals
  logInfo m!"subgoals: {subgoals}"
  for g in subgoals do
    if ! (← g.isAssigned) then
      --g.instantiateMVars
      try
        let _ ← runTactic g simp
      finally
        setGoals [g]
        backChaining ls

elab "back_chaining" ts:ident*: tactic => do
  let es := ts.toList.map λ t: TSyntax `ident ↦ Term.elabTerm t none
  backChaining es
