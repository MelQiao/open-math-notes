import FourHigh
import FourLiftSound

/-! # Completeness of the interval lifting test for w ≥ 3 -/

namespace DecimalFixedPoint.Four

open DecimalFixedPoint.Uniform

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " %ₙ " => Nat.mod
local infixl:70 " /ₙ " => Nat.div

variable {Q Z V F D C M hi k t y q : ℕ}

private theorem stride_step (Q Z V F D C hi k y : ℕ) :
    stride Q Z V F D C hi (k+1) y =
    bif Nat.ble hi y then true else
      decode Q ((D *ₙ y +ₙ C) /ₙ F) (Z *ₙ y +ₙ V) &&
        stride Q Z V F D C hi k (y +ₙ F) := rfl

private theorem stride_at (h : stride Q Z V F D C hi k y = true)
    (hl : y ≤ t) (hu : t < hi) (hd : F ∣ t-y) (he : t < y+k*F) :
    decode Q ((D*t+C)/F) (Z*t+V) = true := by
  induction k generalizing y with
  | zero => simp only [zero_mul] at he;omega
  | succ k ih =>
    simp only [stride_step,Bool.cond_eq_ite,Nat.ble_eq,if_neg (by omega : ¬ hi ≤ y),
      Bool.and_eq_true,Nat.mul_eq,Nat.add_eq,rawDiv] at h
    rcases hl.eq_or_lt with hl | hl
    · rw [← hl]
      exact h.1
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) hd
    rw [Nat.succ_mul] at he
    refine ih h.2 (by omega) ?_ (by omega)
    rw [← Nat.sub_sub]
    exact Nat.dvd_sub hd (dvd_refl _)

private theorem chunk_step (Q Z V F D C hi k y : ℕ) :
    chunk Q Z V F D C hi (k+1) y =
      bif Nat.ble hi y then Tri.Jobs.single true 0 else
        .pair (chunk Q Z V F D C hi k y)
          (chunk Q Z V F D C hi k (y +ₙ Nat.pow 2 (8+k) *ₙ F)) := rfl

theorem pair_both {i j : Tri.Jobs} (h : (Tri.Jobs.pair i j).accept = true) :
    i.accept = true ∧ j.accept = true := (Bool.and_eq_true _ _).mp h

private theorem chunk_at (h : (chunk Q Z V F D C hi k y).accept = true)
    (hl : y ≤ t) (hu : t < hi) (hd : F ∣ t-y) (he : t < y+2^(8+k)*F) :
    decode Q ((D*t+C)/F) (Z*t+V) = true := by
  induction k generalizing y with
  | zero => exact stride_at (k := 256) h hl hu hd he
  | succ k ih =>
    simp only [chunk_step,Bool.cond_eq_ite,Nat.ble_eq,if_neg (by omega : ¬ hi ≤ y),
      Nat.mul_eq,Nat.add_eq,Nat.pow_eq] at h
    obtain ⟨h1,h2⟩ := pair_both h
    by_cases hit : t < y+2^(8+k)*F
    · exact ih h1 hl hd hit
    rw [show 8+(k+1)=8+k+1 by omega,pow_succ,show 2^(8+k)*2*F=2^(8+k)*F*2 by ring] at he
    refine ih h2 (by omega) ?_ (by omega)
    rw [← Nat.sub_sub]
    exact Nat.dvd_sub hd (dvd_mul_left _ _)

theorem recover_at (h : (recover Q Z V F D C hi).accept = true)
    (hf : 1 < F) (hu : t < hi) (he : M*F=D*t+C) :
    decode Q M (Z*t+V) = true := by
  obtain ⟨h1,h2⟩ := pair_both h
  simp only [Tri.Jobs.accept,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,rawMod,
    Nat.mul_eq,Nat.add_eq,Nat.sub_eq] at h1
  have hd : F ∣ D*t+C := he ▸ dvd_mul_left F M
  have hm := lift_mod hf h1.1 hd
  have hl := first_offset (Nat.zero_le t) hm
  simp only [Nat.add_zero,Nat.zero_add,Nat.mod_mod] at hl
  have hv := chunk_at h2 hl.1 hu hl.2 (hu.trans_le h1.2)
  rw [← he,Nat.mul_div_cancel _ (by omega)] at hv
  exact hv

private theorem allHigh_step (k q : ℕ) :
    allHigh (k+1) q =
      bif Nat.ble 4473 q then Tri.Jobs.single true 0 else
        .pair (allHigh k q) (allHigh k (q +ₙ Nat.pow 2 (k+1))) := rfl

private theorem allHigh_at (h : (allHigh k y).accept = true)
    (hl : y ≤ q) (hu : q < 4473) (he : q%2 = y%2) (hb : q < y+2^(k+1)) :
    (high q).accept = true := by
  induction k generalizing y with
  | zero =>
    rw [show q=y by omega]
    exact h
  | succ k ih =>
    simp only [allHigh_step,Bool.cond_eq_ite,Nat.ble_eq,if_neg (by omega : ¬4473 ≤ y),
      Nat.add_eq,Nat.pow_eq] at h
    obtain ⟨h1,h2⟩ := pair_both h
    by_cases hit : q < y+2^(k+1)
    · exact ih h1 hl he hit
    rw [pow_succ] at hb
    exact ih h2 (by omega) (by rw [pow_succ];omega) (by omega)

theorem high_at {w : ℕ} (hc : highJobs.accept = true)
    (hq : q.Prime) (hl : 101 ≤ q) (hu : q < 4473) (hw : w = 3 ∨ w = 4) :
    (power q (shift q) w).accept = true := by
  have ho := hq.eq_two_or_odd.resolve_left (by omega)
  have ht := allHigh_at (k := 12) hc hl hu (by omega) (by omega)
  simp only [high,candidate_true hq,Bool.cond_true,scale_eq hq.pos (by omega)] at ht
  rcases hw with rfl|rfl
  · exact (pair_both ht).1
  · exact (pair_both ht).2

end DecimalFixedPoint.Four
