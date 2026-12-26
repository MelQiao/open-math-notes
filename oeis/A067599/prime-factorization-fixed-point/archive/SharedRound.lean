import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Choosing the stopping step with integer widths only -/

namespace DecimalFixedPoint.Shared

variable {t v X j : ℕ}

private theorem force_place (hX : 1000 ≤ X)
    (hjt : 2*j*t ≤ 2*v+3*t)
    (h : X^(108*(v+t)) < 10^(t^2)) :
    (X^9)^(8*j) < 10^t := by
  by_contra! hu
  have hv := Nat.pow_le_pow_left hu (2*t)
  apply (not_le_of_gt (Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0)))
  calc
    _ = (10^t)^(2*t) := by rw [← pow_mul,← pow_mul];congr 1;ring
    _ ≤ ((X^9)^(8*j))^(2*t) := hv
    _ = X^(144*j*t) := by rw [← pow_mul,← pow_mul];congr 1;ring
    _ ≤ X^(108*(v+t)*2) := by
      apply Nat.pow_le_pow_right (by omega)
      linarith only [hjt,show (0:ℕ) ≤ v by omega]
    _ = _ := by rw [pow_mul]

private theorem step_two (hX : 1000 ≤ X) (ht : 1 ≤ t)
    (h : 10^t ≤ X^2*10^v) (hjt : 2*v+t ≤ 2*j*t)
    (hl : (X^9)^(8*j) < 10^t) : 2 ≤ j := by
  have hp : 1 ≤ j := by
    by_contra! hz
    rw [show j=0 by omega] at hjt
    omega
  by_contra! hu
  rw [show j=1 by omega] at hjt hl
  have hs : (10^v)^2 ≤ 10^t := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he : 10^t ≤ X^4 := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 10^t)
    calc
      _ = (10^t)^2 := by ring
      _ ≤ (X^2*10^v)^2 := Nat.pow_le_pow_left h _
      _ = X^4*(10^v)^2 := by ring
      _ ≤ X^4*10^t := Nat.mul_le_mul_left _ hs
  rw [← pow_mul] at hl
  exact hl.not_ge (he.trans (Nat.pow_le_pow_right (by omega) (by decide)))

private theorem sq_order {a b : ℕ} (he : a^2 ≤ b^2) : a ≤ b := by
  by_contra! h
  exact he.not_gt (Nat.pow_lt_pow_left h (by decide))

/-- A violation of the claimed bound supplies a step j for the real
argument and a common decimal divisor m for the modular argument. -/
theorem stopping_step (ht : 1 ≤ t) (hX : 1000 ≤ X)
    (he : 10^t ≤ X^2*10^v) (h : X^(108*(v+t)) < 10^(t^2)) :
    ∃ j m : ℕ, 2 ≤ j ∧ 100*(X^9)^3 ≤ 10^t ∧
      (X^9)^(4*j)*10^v ≤ (10^t)^j ∧
      (X^9)^(4*j)*(10^t)^j ≤ (10^t)^2*10^v ∧
      (X^9)^(4*j) ≤ 10^t ∧ (X^9)^(8*j-1) < m ∧ m ∣ 10^v ∧ m ∣ 10^t := by
  let j := (2*v+3*t)/(2*t)
  have ht' : 0 < 2*t := by omega
  have h₁ : 2*j*t ≤ 2*v+3*t := by
    rw [show 2*j*t=j*(2*t) by ring]
    exact Nat.div_mul_le_self _ _
  have h₂ : 2*v+t ≤ 2*j*t := by
    have hu := Nat.mod_lt (2*v+3*t) ht'
    have hv := Nat.mod_add_div (2*v+3*t) (2*t)
    rw [show 2*j*t=2*t*((2*v+3*t)/(2*t)) by unfold j;ring]
    omega
  have hl := force_place hX h₁ h
  have hj := step_two hX ht he h₂ hl
  have hp : 1 ≤ X := by omega
  have hq : 0 < X^9 := by positivity
  have hr : X^2 ≤ X^9 := Nat.pow_le_pow_right hp (by decide)
  have hb : ((X^9)^(4*j))^2 ≤ 10^t := by
    rw [← pow_mul,show 4*j*2=8*j by ring]
    exact hl.le
  have hh : (X^9)^(8*j-1) < 10^v := by
    by_contra! hh
    apply hl.not_ge
    calc
      _ ≤ X^2*10^v := he
      _ ≤ X^9*(X^9)^(8*j-1) := Nat.mul_le_mul hr hh
      _ = _ := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ 8*j)]
  refine ⟨j,10^(min v t),hj,?_,?_,?_,?_,?_,
    Nat.pow_dvd_pow _ (min_le_left _ _),Nat.pow_dvd_pow _ (min_le_right _ _)⟩
  · calc
      _ ≤ X^9*(X^9)^3 := Nat.mul_le_mul_right _
        (le_trans (by omega : 100 ≤ X) (by simpa using Nat.pow_le_pow_right hp (show 1 ≤ 9 by decide)))
      _ = (X^9)^4 := by ring
      _ ≤ (X^9)^(8*j) := Nat.pow_le_pow_right hq (by omega)
      _ ≤ _ := hl.le
  · apply sq_order
    rw [mul_pow]
    calc
      _ ≤ 10^t*(10^v)^2 := Nat.mul_le_mul_right _ hb
      _ = 10^(2*v+t) := by rw [pow_add,mul_comm,← pow_mul, Nat.mul_comm v 2]
      _ ≤ 10^(2*j*t) := Nat.pow_le_pow_right (by decide) h₂
      _ = _ := by rw [← pow_mul,← pow_mul];congr 1;ring
  · apply sq_order
    rw [mul_pow]
    calc
      _ ≤ 10^t*((10^t)^j)^2 := Nat.mul_le_mul_right _ hb
      _ = 10^(t+2*j*t) := by rw [pow_add,← pow_mul,← pow_mul];congr 2;ring
      _ ≤ 10^(4*t+2*v) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_add];congr 1;ring
  · exact (Nat.pow_le_pow_right hq (by omega : 4*j ≤ 8*j)).trans hl.le
  · rcases le_total v t with hv|hv
    · rwa [min_eq_left hv]
    · rw [min_eq_right hv]
      exact lt_of_le_of_lt (Nat.pow_le_pow_right hq (by omega)) hl

end DecimalFixedPoint.Shared
