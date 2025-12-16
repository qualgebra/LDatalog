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

#print q0
#print q1

#check HasDerivAt
#check hasDerivAt_sin
