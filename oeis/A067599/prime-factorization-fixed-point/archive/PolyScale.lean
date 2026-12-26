import PolyDivide
import PolyCode

/-! # From a divisibility at an integer to a bound -/

namespace DecimalFixedPoint.PolyTail

noncomputable section

open Polynomial

variable {l : List Entry} {i j : Entry} {A g c H B : ℝ} {a n r s D : ℕ}

theorem scale_cap {T : ℝ[X]} (ht : Cap (C c*T) B) (hb : (a:ℝ)+B ≤ H)
    (D : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    Cap (C ((s:ℝ)*a)+X^D*(C ((r:ℝ)*c)*T)) ((r:ℝ)*s*H) := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have h₁ := (Cap.nat s).mul (Cap.nat a)
  have h₂ := (Cap.pow D).mul ((Cap.nat r).mul ht)
  rw [map_mul,map_mul,mul_assoc (C (r:ℝ))]
  apply (h₁.add h₂).raise
  have h₃ := mul_le_mul_of_nonneg_right hr' (by positivity : 0 ≤ (s:ℝ)*a)
  have h₄ := mul_le_mul_of_nonneg_right hs'
    (mul_nonneg (Nat.cast_nonneg r) ht.nonneg)
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (r:ℝ)*s)]

theorem bound_at {P : ℝ[X]} {M : ℝ} (h : Good (i::j::l)) (hi : i.w = 1) (hb : 2*j.w+2 ≤ A)
    (hg : 0 < g) (ha : 0 < a) (hc : 0 < c) (hd : 0 < D)
    (hx : 1 ≤ (n:ℝ)) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hp : Cap P H) (ht : Cap (C c*code A (i::j::l)) B)
    (hh : 1 ≤ H) (hu : (a:ℝ)+B ≤ H)
    (hm : M ≠ 0) (he : P = C M*den (offsetsOf (i::j::l)) g)
    (hval : Hit P (C ((s:ℝ)*a)+X^D*(C ((r:ℝ)*c)*code A (i::j::l))) n) :
    (n:ℝ) ≤ (2*H)^(D+2)*(r:ℝ)*s := by
  by_contra! hh'
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hr₀ : 0 < (r:ℝ) := by linarith
  have hs₀ : 0 < (s:ℝ) := by linarith
  have ht' := scale_cap ht hu D hr hs
  have hD : P.natDegree = (offsetsOf (i::j::l)).length := by
    rw [he,natDegree_C_mul hm,
      den_degree (by simp)]
  have hp' : 0 < P.natDegree := by simp [hD]
  have hH : 1 ≤ 2*H := by linarith
  have hz : 2*H < n := by
    apply lt_of_le_of_lt _ hh'
    have h₀ : 2*H ≤ (2*H)^(D+2) := by
      simpa using (pow_le_pow_right₀ hH (show 1 ≤ D+2 by omega))
    have hm₀ := zero_le_one.trans (hH.trans h₀)
    exact (h₀.trans (le_mul_of_one_le_right hm₀ hr')).trans
      (le_mul_of_one_le_right (mul_nonneg hm₀ hr₀.le) hs')
  have hd' : (C ((s:ℝ)*a)+X^D*(C ((r:ℝ)*c)*code A (i::j::l))).natDegree <
      P.natDegree+(D+1) := by
    apply Nat.lt_succ_of_le
    apply natDegree_add_le_of_degree_le (by rw [natDegree_C];omega)
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow,add_comm D,hD]
    exact Nat.add_le_add_right ((natDegree_C_mul_le _ _).trans (code_degree _ _)) _
  have hz' : 2*((r:ℝ)*s*H)*(2*H)^(D+1) < n := by
    rw [pow_succ (2*H) (D+1)] at hh'
    linarith only [hh']
  obtain ⟨Q,hQ⟩ := force hp ht' hval hx hp' hz hH hz' hd'
  apply no_quotient (Q := C M*Q) h hi hb hg
    (show 0 < (s:ℝ)*a by positivity) (mul_pos hr₀ hc) hd
  rw [he] at hQ
  unfold Identity
  rw [hQ]
  ring

end

end DecimalFixedPoint.PolyTail

