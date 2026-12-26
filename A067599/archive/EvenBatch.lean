import EvenData
import Lean.Elab.Tactic.Decide

/-!
# Checking the finite search in batches

The schedule has no logical role. It only chooses where to apply
`Test.split` and where to use `decide +kernel`. In particular a bad
leaf cannot be hidden by the scheduler.
-/

namespace DecimalFixedPoint.Even

private inductive Schedule where
  | leaf (size : Nat)
  | pair (left right : Schedule)

private def schedule (cap : Nat) : Test → Schedule
  | .ok => .leaf 1
  | .bad => .leaf 1
  | .both l r =>
    let x := schedule cap l
    let y := schedule cap r
    match x, y with
    | .leaf i, .leaf j => if i+j ≤ cap then .leaf (i+j) else .pair x y
    | _, _ => .pair x y

open Lean Elab Tactic

private def checkSchedule : Schedule → TacticM Unit
  | .leaf _ => do evalTactic (← `(tactic| decide +kernel))
  | .pair l r => do
    evalTactic (← `(tactic| apply Test.split))
    checkSchedule l
    checkSchedule r

elab "checkEvenCases" : tactic => checkSchedule (schedule 3600 allCases)

end DecimalFixedPoint.Even
