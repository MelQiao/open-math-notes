import FermatSteps
import Lean.Meta.Closure

/-! # Kernel-checked modular powers with one auxiliary equality per chunk -/

namespace DecimalFixedPoint.DecimalFermat

private theorem final_ne (q x z : ℕ) (h : (x == z)=false) : run q x 0 ≠ z := by
  intro he
  rw [run] at he
  simp [he] at h

open Lean Elab Tactic Meta

/-- The generated equalities are checked by the kernel. Replaying the module
checks each equality again. No native reduction is trusted. -/
elab "serialWitness" a:num b:num d:num : tactic => do
  let a := a.getNat
  let b := b.getNat
  let d := d.getNat
  let q := (a*10^d+1)/b
  let app (nm : Name) (args : Array Nat) :=
    mkAppN (mkConst nm) (args.map mkRawNatLit)
  let goal ← getMainGoal
  replaceMainGoal (← goal.apply (app ``excludes #[a,b,d,q]))
  evalTactic (← `(tactic| decide +kernel))
  let z := 2^(b-1)%q
  let mut x := 2^a%q
  let mut t := d
  let size := max 1 (min 500 (15000000/d))
  let mut steps : Array Expr := #[]
  while t > 0 do
    let k := min size t
    let mut y := x
    for _ in [:k] do
      y := tenth q y
    let ty ← mkEq (app ``run #[q,x,k]) (mkRawNatLit y)
    let eq ← mkAuxTheorem ty (← mkEqRefl (mkRawNatLit y)) (cache := false)
    t := t-k
    steps := steps.push (mkApp (app ``chunk #[q,x,k,y,t,z]) eq)
    x := y
  if x == z then
    throwError "This base did not prove compositeness"
  let last := mkApp (app ``final_ne #[q,x,z]) (← mkEqRefl (mkConst ``Bool.false))
  let proof := steps.foldr (fun st r => mkApp st r) last
  (← getMainGoal).assign proof
  replaceMainGoal []

end DecimalFixedPoint.DecimalFermat
