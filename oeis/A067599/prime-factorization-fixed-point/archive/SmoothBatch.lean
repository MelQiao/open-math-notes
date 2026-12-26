import SmoothScan
import Lean.Elab.Tactic.Decide

/-! # Bounded batches, without unfolding the search during unification

At a leaf the first projection keeps the entire job. Batching therefore
does not rely on the traversal used to choose split positions.
-/

namespace DecimalFixedPoint.Smooth

open Tri

def first : Jobs → Jobs
  | .single b w => .single b w
  | .pair x _ => x

def second : Jobs → Jobs
  | .single _ _ => .single true 0
  | .pair _ y => y

theorem split {j : Jobs} (h₁ : (first j).accept = true) (h₂ : (second j).accept = true) :
    j.accept = true := by
  cases j with
  | single => exact h₁
  | pair => exact Jobs.split h₁ h₂

open Lean Elab Tactic

private inductive Plan where
  | one (w : Nat)
  | pair (l r : Plan)

private def plan (cap : Nat) : Jobs → Plan
  | .single _ w => .one w
  | .pair l r =>
    let x := plan cap l
    let y := plan cap r
    match x, y with
    | .one i, .one j => if i+j ≤ cap then .one (i+j) else .pair x y
    | _,_ => .pair x y

private def replay : Plan → TacticM Unit
  | .one _ => do evalTactic (← `(tactic| decide +kernel))
  | .pair l r => do
    evalTactic (← `(tactic| apply Smooth.split))
    replay l
    replay r

def certify (cap : Nat) (j : Jobs) : TacticM Unit := replay (plan cap j)

end DecimalFixedPoint.Smooth
