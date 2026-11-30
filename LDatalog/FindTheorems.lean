module

public import Lean
public meta import Lean

public meta section

open Lean Meta Elab.Tactic Meta.Tactic
open Lean Elab Command Lean.Meta Lean.Elab.Term
open Lean.Parser.Term Elab.Tactic Meta.Tactic
open Lean.Parser.Command
open Meta
open Std

def arity (env: Environment) (n:Name): Nat :=
  let ty := env.find? n
  match ty with
  | some ci => ci.type.getForallArity
  | _ => 0

def getTheorems (p: ConstantInfo → Bool): MetaM (List Name) := do
  let env ← getEnv
  let cs := SMap.toList (env.constants)
  let thms := Prod.fst <| List.unzip <| cs.filter (p ∘ Prod.snd)
  return thms
