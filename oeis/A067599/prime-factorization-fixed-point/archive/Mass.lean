import Span
import Mathlib.Data.Nat.Factorial.Basic

/-! # Kernel certificates for a common multiple for small covering systems

For a cover by K residue classes, every indispensable modulus divides
(K+K/2)!·2^K. The combinatorial argument is independent of this calculation.
-/

namespace DecimalFixedPoint.Span

def mass (K : ℕ) := (K+K/2).factorial * 2^K

def interval : ℕ → ℕ → ℕ
  | 0, a => a
  | j+1, a => interval j a * interval j (a+2^j)

theorem interval_spec (j a : ℕ) : interval j a = a.ascFactorial (2^j) := by
  induction j generalizing a with
  | zero =>
    rw [interval,pow_zero]
    change a = (a+0)*1
    simp
  | succ j ih =>
    rw [interval,ih,ih,Nat.ascFactorial_mul_ascFactorial,pow_succ,mul_two]

theorem joinInterval (j a x y z : ℕ) (hl : interval j a = x)
    (hr : interval j (a+2^j) = y) (hv : x*y=z) :
    interval (j+1) a = z := by rw [interval,hl,hr,hv]

theorem mass_eq (j x y z : ℕ) (hl : interval (j+1) 1 = x)
    (hr : interval j (1+2^(j+1)) = y) (hv : x*y*2^(2^(j+1))=z) :
    mass (2^(j+1)) = z := by
  rw [interval_spec] at hl hr
  rw [← hv,← hl,← hr,Nat.ascFactorial_mul_ascFactorial,Nat.one_ascFactorial,mass,
    show 2^(j+1)/2 = 2^j by rw [pow_succ,Nat.mul_div_cancel _ (by decide)]]

theorem use_mass (j x q h : ℕ) (hx : mass (2^j) = x) (hc : safe q h x) :
    safe q h (mass (2^j)) := hx.symm ▸ hc

open Lean Elab Tactic

private def buildInterval : Nat → Nat → Nat → TacticM Unit
  | 0, _, _ => byKernel
  | j+1, a, z => do
    if j < 14 then byKernel
    else
      let x := interval j a
      let y := interval j (a+2^j)
      applyNums ``joinInterval #[j,a,x,y,z]
      buildInterval j a x
      buildInterval j (a+2^j) y
      byKernel

private def buildMass (j x y l : Nat) : TacticM Unit := do
  applyNums ``mass_eq #[j,x,y,l]
  buildInterval (j+1) 1 x
  buildInterval j (1+2^(j+1)) y
  byKernel

elab "checkMass" k:num a:num d:num b:num h:num : tactic => do
  let i := k.getNat
  let q := (a.getNat * 10^d.getNat + 1) / b.getNat
  let h := h.getNat
  let j := i-1
  let x := interval i 1
  let y := interval j (1+2^i)
  let l := x*y*2^(2^i)
  applyNums ``use_mass #[i,l,q,h]
  buildMass j x y l
  buildSafe q h l (i+3)

end DecimalFixedPoint.Span
