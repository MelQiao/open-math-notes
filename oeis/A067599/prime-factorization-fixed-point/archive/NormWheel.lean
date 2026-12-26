import TriMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Lean.Elab.Tactic.Decide

/-! # A modular test for a square at a power of ten -/

namespace DecimalFixedPoint.NormWheel

open Tri

variable {H p b c X n r : ℕ}

def valid (H p : ℕ) : Bool :=
  decide (2 < p ∧ primeTest p = true ∧ p%2 = 1 ∧ p < 16^4 ∧ H+2 < 16^20 ∧ powMod p 10 20 H = 1)

def possible (b c r p : ℕ) : Bool :=
  let t := b^2 + 4*c*powMod p 10 20 (r+2) + 400*b*c*(p-1)
  powMod p (t%p) 4 (p/2) ≤ 1

def Matches (b c n X : ℕ) : Prop :=
  X^2+400*b*c=b^2+4*c*10^(n+2)

private theorem period (hp : 2 < p) (hh : 10^H%p=1) (hr : n%H=r) :
    10^(n+2) ≡ 10^(r+2) [MOD p] := by
  have ht : 10^H ≡ 1 [MOD p] := hh.trans (Nat.mod_eq_of_lt (by omega : 1 < p)).symm
  have he := (ht.pow (n/H)).mul_left (10^(r+2))
  rw [one_pow,mul_one,← pow_mul,← pow_add,
    show r+2+H*(n/H)=n+2 by have := Nat.mod_add_div n H;omega] at he
  exact he

private theorem euler (hp : 2 < p) (hp' : p.Prime) (ho : p%2=1) :
    (X^2)^(p/2)%p ≤ 1 := by
  rw [← pow_mul,show 2*(p/2)=p-1 by omega]
  by_cases h : p ∣ X
  · have : p ∣ X^(p-1) := dvd_pow h (by omega)
    rw [Nat.mod_eq_zero_of_dvd this]
    omega
  have h₁ := Nat.ModEq.pow_card_sub_one_eq_one hp' (hp'.coprime_iff_not_dvd.mpr h).symm
  rw [Nat.ModEq,Nat.mod_eq_of_lt (by omega : 1 < p)] at h₁
  exact h₁.le

theorem possible_of_square (h : Matches b c n X) (hh : 0 < H)
    (hv : valid H p = true) (hr : n%H=r) : possible b c r p = true := by
  unfold valid at hv
  obtain ⟨hp,hp',ho,hl,hH,hpow⟩ := of_decide_eq_true hv
  have hpr := (primeTest_iff.mp hp').1
  rw [powMod_eq _ _ _ _ (by omega)] at hpow
  have hr' : r+2 < 16^20 := by
    have := Nat.mod_lt n hh
    omega
  have he := ((period hp hpow hr).trans (powMod_modEq p 10 20 _ hr').symm).mul_left (4*c)
  have hd : 400*b*c*p ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have h₂ := (he.add_left (b^2)).add_right (400*b*c*(p-1))
  unfold Matches at h
  have ht : 400*b*c+400*b*c*(p-1)=400*b*c*p := by
    simpa only [mul_one,show 1+(p-1)=p by omega] using (mul_add (400*b*c) 1 (p-1)).symm
  rw [← h,add_assoc,ht] at h₂
  have h₃ := (hd.add_left (X^2)).symm.trans h₂
  rw [add_zero] at h₃
  unfold possible
  simp only [decide_eq_true_eq]
  rw [powMod_eq _ _ _ _ (by omega),← Nat.pow_mod,← (h₃.pow (p/2) : _ % p = _ % p)]
  exact euler hp hpr ho

end DecimalFixedPoint.NormWheel
