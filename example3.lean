module

import LDatalog

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Lean
import Lean.Elab.Term

open Lean Meta Elab.Tactic Meta.Tactic
open Lean Elab Command Lean.Meta Lean.Elab.Term
open Lean.Parser.Term Elab.Tactic Meta.Tactic
open Lean.Parser.Command
open Meta
open Std

open Real

def drv: (ℝ → ℝ) → (ℝ → ℝ) → Prop := λf f' ↦ ∀x:ℝ, HasDerivAt f (f' x) x

datalog {

use hasDerivAt_sin, hasDerivAt_cos, HasDerivAt.add.

q0: drv(Real.sin, h?)?
q1: drv(λ x ↦ Real.cos x + Real.sin x, g?)?
}

/--
info:
theorem q0 : drv sin cos :=
hasDerivAt_sin
-/
#guard_msgs in
#print q0

/--
info:
theorem q1 : drv (fun x => cos x + sin x) fun x => -sin x + cos x :=
fun x => HasDerivAt.add (hasDerivAt_cos x) (hasDerivAt_sin x)
-/
#guard_msgs in
#print q1
