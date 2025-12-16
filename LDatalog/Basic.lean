import Lean
import Lean.Elab.Term
import LDatalog.FindTheorems

open Lean Elab Command Lean.Meta Lean.Elab.Term
open Lean.Parser.Command
open Meta
open Std
open Parser
open tactic

namespace LDatalog

register_label_attr datalog_rule

declare_syntax_cat Args
syntax " ( " term,* " ) ": Args

declare_syntax_cat atom
syntax ident Args: atom
syntax "(" term ")": atom

def parseAtom (a: TSyntax `atom) : CommandElabM (Term × Name) := do
    match a with
    | `(atom| ($t:term)) =>
        return (t, Name.anonymous)
    | _ =>
        let n: TSyntax `term := TSyntax.mk a.raw[0]!
        let as' := a.raw[1]!.getArgs[1]!.getArgs
        let as := TSyntaxArray.mk <| as'.filter λ t ↦ not (t.isToken ",")
        return (← `($n:term $as:term*), n.raw.getId)

declare_syntax_cat fact
syntax atom " . ": fact

declare_syntax_cat query
syntax atom " ? ": query

declare_syntax_cat rule
syntax atom " :- " atom,* " . ": rule

declare_syntax_cat statement
syntax fact : statement
syntax rule : statement
syntax query: statement
syntax ident " : " fact: statement
syntax ident " : " rule: statement
syntax ident " : " query: statement
syntax "use " ident,* " . " : statement

def elabFact (l: Option Ident): TSyntax `fact → CommandElabM (TSyntaxArray `ident)
| `(fact| $f:atom .) => do
    let (a, _) ← parseAtom f
    let id ←
        match l with
        | some x => pure x
        | none => mkFreshIdent (← `("axiom"))
    let stx ← `(@[datalog_rule] axiom $id:ident : $a)
    elabCommand stx
    logInfo m!"{a} {stx}"
    return #[id]
| _ => throwError ""

def createMVars (t: TSyntax `term): TermElabM (TSyntax `term) := do
    let t' ← t.raw.replaceM λ x ↦ do
        if x.isIdent then
            let y := x.getId
            if y.toString.endsWith "?" then `(_)
            else pure none
        else pure none
    let t'': TSyntax `term := TSyntax.mk t'
    return t''

/-
    Note: for some reason this fails when it runs in CommandElabM
-/
def runQuery (goal': TSyntax `term): TermElabM (Expr × Expr) := do
    let goal ← createMVars goal'
    let goalExpr ← Term.elabTerm goal none
    logInfo m!"goalExpr: {goalExpr}"

    let lbl := mkIdent `datalog_rule
    let tac ← `(tactic| intros; solve_by_elim using $lbl)
    logInfo m!"tactic: {tac}"

    let goalMV ← mkFreshExprMVar (some goalExpr)
    logInfo m!"goalMV: {goalMV}"
    let _ ← runTactic goalMV.mvarId! tac

    let result ← instantiateMVars goalMV
    let goal ← instantiateMVars goalExpr
    return (result, goal)

def elabQuery (l: Option Ident): TSyntax `query → CommandElabM (TSyntaxArray `ident)
| `(query| $q:atom ?) => do
    let (a', _) ← parseAtom q
    logInfo m!"adjusted term: {a'}"
    let id ←
        match l with
        | some x => pure x
        | none => mkFreshIdent (← `("query"))
    let (prf, th) ← liftTermElabM <| runQuery a'
    logInfo m!"prf: {prf}"
    logInfo m!"th: {th}"
    let thStx ← liftTermElabM <| PrettyPrinter.delab th
    let prfStx ← liftTermElabM <| PrettyPrinter.delab prf
    let stx ← `(@[datalog_rule] theorem $id:ident : $thStx := $prfStx)

    elabCommand stx

    return #[id]
| _ => throwError ""

def elabRule (l: Option Ident): TSyntax `rule → CommandElabM (TSyntaxArray `ident)
| `(rule| $h:atom :- $b:atom,* .) => do
        let (h', _) ← parseAtom h
        let b'' ← b.getElems.mapM parseAtom
        let b' := b''.unzip.1
        let n ←
            match l with
            | some x => pure x
            | none => mkFreshIdent (← `(prop))
        let b'' ← b'.foldrM (λ x y ↦ `($x → $y)) h'
        let stx ← `(@[datalog_rule] axiom $n : $b'')
        logInfo m!"{stx}"
        elabCommand stx
        return #[n]
| _ => throwError ""

def elabStatement: TSyntax `statement → CommandElabM (TSyntaxArray `ident)
| `(statement| $f:fact) => elabFact none f
| `(statement| $r:rule) => elabRule none r
| `(statement| $q:query) => elabQuery none q
| `(statement| $l:ident : $f:fact) => elabFact l f
| `(statement| $l:ident : $r:rule) => elabRule l r
| `(statement| $l:ident : $q:query) => elabQuery l q
| `(statement| use $ids:ident,* .) => do
        logInfo m!"using {ids.getElems}"
        let es := ids.getElems
        for e in es do
            let cmd ← `(attribute [local datalog_rule] $e)
            elabCommand cmd
        return es
| _ => throwError ""

elab "datalog" "{" ss: statement* "}" : command => do
    let _ ← ss.foldlM (λ (ls: Array Ident) s ↦ do return (← elabStatement s) ++ ls) #[]

end LDatalog
