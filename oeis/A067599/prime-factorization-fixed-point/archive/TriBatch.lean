import TriTable
import Lean.Elab.Tactic.Decide

/-!
# Batching kernel reductions

The cost estimate is only used to decide when to split a conjunction.
At every node we either supply both proofs or check the entire subtree.
-/

namespace DecimalFixedPoint.Tri

private inductive Schedule where
  | one (n : Nat)
  | pair (l r : Schedule)

private def schedule (cap : Nat) : Jobs → Schedule
  | .single _ k => .one k
  | .pair l r =>
    let x := schedule cap l
    let y := schedule cap r
    match x, y with
    | .one i, .one j => if i+j ≤ cap then .one (i+j) else .pair x y
    | _, _ => .pair x y

open Lean Elab Tactic

private def proveJobs : Schedule → TacticM Unit
  | .one _ => do evalTactic (← `(tactic| decide +kernel))
  | .pair l r => do
    evalTactic (← `(tactic| apply Jobs.split))
    proveJobs l
    proveJobs r

def certify (cap : Nat) (jobs : Jobs) : TacticM Unit := proveJobs (schedule cap jobs)

elab "verifyRows" : tactic => certify 24000 (rowJobs catalogue)
elab "verifyScan" : tactic => certify 2600 (scan catalogue)

end DecimalFixedPoint.Tri
