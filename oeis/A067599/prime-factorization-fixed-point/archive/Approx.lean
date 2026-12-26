import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Encoding a prime in a short interval

Given a modulus M and a scale F, choose a single approximation u/v to F/M.
For a large crossing prime p, the same approximation works for all candidate
p of this width. A short interval contains a *positive* multiple L of p.
All distances below are expressed by two inequalities in natural numbers.
-/

namespace DecimalFixedPoint.Counting

variable {M F t : ℕ}

private theorem same_bin {x y : ℕ} (hM : 0 < M)
    (he : t * x / M = t * y / M) : t * x < t * y + M := by
  have hx := Nat.div_add_mod (t*x) M
  rw [he] at hx
  have hy := Nat.mul_div_le (t*y) M
  have := Nat.mod_lt (t*x) hM
  omega

/-- Approximate F/M using a denominator at most t. -/
structure Near (M F t v u : ℕ) : Prop where
  pos : 0 < v
  le : v ≤ t
  lower : t * (u*M) < t * (v*F) + M
  upper : t * (v*F) < t * (u*M) + M

private theorem near_of_lt {i j : ℕ} (hM : 0 < M) (hlt : i < j) (hjt : j ≤ t)
    (he : t * (i*F % M) / M = t * (j*F % M) / M) :
    Near M F t (j-i) (j*F/M - i*F/M) := by
  have lo := same_bin hM he
  have hi := same_bin hM he.symm
  have hj := Nat.div_add_mod (j*F) M
  have hi' := Nat.div_add_mod (i*F) M
  have hq : i*F/M ≤ j*F/M := Nat.div_le_div_right (Nat.mul_le_mul_right _ hlt.le)
  have h : (j-i)*F + i*F % M = (j*F/M - i*F/M)*M + j*F % M := by
    have h₁ := congrArg (· * F) (Nat.sub_add_cancel hlt.le)
    have h₂ := congrArg (M * ·) (Nat.sub_add_cancel hq)
    rw [Nat.add_mul] at h₁
    rw [Nat.mul_add, mul_comm M (j*F/M - i*F/M)] at h₂
    omega
  have hh := congrArg (t * ·) h
  rw [Nat.mul_add, Nat.mul_add] at hh
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem near_exists (hM : 0 < M) (F : ℕ) (ht : 0 < t) :
    ∃ pair : ℕ × ℕ, Near M F t pair.1 pair.2 := by
  let bin (i : Fin (t+1)) : Fin t :=
    ⟨t * (i.val*F % M) / M, (Nat.div_lt_iff_lt_mul hM).mpr
      (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hM) ht)⟩
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt bin (by simp)
  have h := congrArg Fin.val he
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hne (Fin.ext h)) with hij | hji
  · exact ⟨(_, _), near_of_lt hM hij (Nat.le_of_lt_succ j.isLt) h⟩
  · exact ⟨(_, _), near_of_lt hM hji (Nat.le_of_lt_succ i.isLt) h.symm⟩

/-- The chosen pair depends on M, F and the bound only. -/
noncomputable def approx (M F t : ℕ) : ℕ × ℕ :=
  if h : 0 < M ∧ 0 < t then (near_exists h.1 F h.2).choose else (1,0)

theorem approx_spec (hM : 0 < M) (F : ℕ) (ht : 0 < t) :
    Near M F t (approx M F t).1 (approx M F t).2 := by
  rw [approx, dif_pos ⟨hM,ht⟩]
  exact (near_exists hM F ht).choose_spec


variable {A K T p Z v u n : ℕ}

private theorem separated (hM : 0 < M) (ht : 0 < T) (h : Near M F (2*T) v u)
    (hz : F < M*Z) (hfar : M = 1 ∨ 2*F < M*Z) : u < v*Z := by
  have hv := h.pos
  have hvZ : 1 ≤ v*Z := Nat.mul_pos hv (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hz))
  have low : 2*(u*M) < 2*(v*F) + M := by
    apply (Nat.mul_lt_mul_left ht).mp
    rw [Nat.mul_add, ← mul_assoc T 2, ← mul_assoc T 2, mul_comm T 2]
    exact h.lower.trans_le (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ ht) _)
  have step := Nat.mul_lt_mul_of_pos_left hz hv
  rw [mul_left_comm v M] at step
  rcases hfar with rfl | hfar
  · simp only [one_mul, mul_one] at low step
    omega
  have step' := Nat.mul_lt_mul_of_pos_left hfar hv
  rw [mul_left_comm v 2, mul_left_comm v M] at step'
  have hbound := Nat.le_mul_of_pos_right M hvZ
  apply (Nat.mul_lt_mul_left hM).mp
  rw [mul_comm M u]
  omega

private theorem close_mul (hT : 0 < T) (hp₀ : 0 < p) (hp : p < K*T) {x y : ℕ}
    (h : 2*T*x < 2*T*y+M) : p*x < p*y + K*M := by
  have hp' := Nat.mul_lt_mul_of_pos_left h hp₀
  rw [Nat.mul_add, mul_left_comm p (2*T), mul_left_comm p (2*T)] at hp'
  apply (Nat.mul_lt_mul_left (by omega : 0 < 2*T)).mp
  rw [Nat.mul_add, ← mul_assoc (2*T) K]
  exact hp'.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right _
    (hp.le.trans (by rw [mul_comm K T, mul_assoc]; omega))) _)


variable {P L : ℕ}

/-- Integer centre J around which the multiple of p is sought. -/
def centre (M A P F v : ℕ) := v * A * P * F / M

private theorem interval (hM : 0 < M) (hK : 0 < K) (hT : 0 < T) (hP : P = K*T)
    (hw : P*F ≤ M*K^2) (hp₀ : 0 < p) (hp : p < P) (h : Near M F (2*T) v u)
    (hn₁ : (A*P+p)*F < n) (hn₂ : n < (A*P+p+1)*F) (hL : M*(L + u*p) = v*n) :
    centre M A P F v ≤ L+K ∧ L ≤ centre M A P F v + 3*K := by
  have hlo := close_mul hT hp₀ (hp.trans_eq hP) h.lower
  have hhi := close_mul hT hp₀ (hp.trans_eq hP) h.upper
  have hwidth : T*F ≤ K*M := by
    apply Nat.le_of_mul_le_mul_left _ hK
    rw [← mul_assoc, ← hP]
    exact hw.trans_eq (by ring)
  have hv : v*F ≤ 2*(K*M) := by
    apply (Nat.mul_le_mul_right F h.le).trans
    rw [mul_assoc]
    exact Nat.mul_le_mul_left 2 hwidth
  have lo := Nat.mul_lt_mul_of_pos_left hn₁ h.pos
  have hi := Nat.mul_lt_mul_of_pos_left hn₂ h.pos
  have h₁ : v*A*P*F < (L+K)*M := by
    linarith only [lo, hlo, hL]
  have h₂ : L*M < v*A*P*F + 3*K*M := by
    linarith only [hi, hhi, hL, hv]
  unfold centre
  constructor
  · exact Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans h₁.le) hM
  · apply Nat.lt_succ_iff.mp
    apply (Nat.mul_lt_mul_right hM).mp
    have hs : v*A*P*F < (v*A*P*F/M + 1)*M := (Nat.div_lt_iff_lt_mul hM).mp (by omega)
    linarith only [hs,h₂]

/-- Convert the crossing prime into a divisor of a positive integer in
an interval of length 4K. Its position recovers the entire fixed point. -/
theorem encode_multiple (hM : 0 < M) (hK : 0 < K) (hT : 0 < T) (hP : P = K*T)
    (hw : P*F ≤ M*K^2) (hp₀ : 0 < p) (hp : p < P) (h : Near M F (2*T) v u)
    (hA : M = 1 ∨ 0 < A) (hn : n = M*p*Z)
    (hn₁ : (A*P+p)*F < n) (hn₂ : n < (A*P+p+1)*F) :
    ∃ L : ℕ, 0 < L ∧ p ∣ L ∧ M*(L+u*p) = v*n ∧
      centre M A P F v ≤ L+K ∧ L ≤ centre M A P F v + 3*K := by
  have he : p*(M*Z) = n := by rw [hn]; ring
  have hz : F < M*Z := by
    apply (Nat.mul_lt_mul_left hp₀).mp
    rw [he]
    exact (Nat.mul_le_mul_right F (Nat.le_add_left p _)).trans_lt hn₁
  have hf : M = 1 ∨ 2*F < M*Z := by
    rcases hA with hA | hA
    · exact Or.inl hA
    right
    apply (Nat.mul_lt_mul_left hp₀).mp
    rw [he, ← mul_assoc]
    have := hp.trans_le (Nat.le_mul_of_pos_left P hA)
    exact (Nat.mul_le_mul_right F (by omega : p*2 ≤ A*P+p)).trans_lt hn₁
  have hs := separated hM hT h hz hf
  let L := p*(v*Z-u)
  have hL : M*(L+u*p) = v*n := by
    unfold L
    rw [mul_comm u p, ← Nat.mul_add, Nat.sub_add_cancel hs.le, hn]
    ring
  exact ⟨L, Nat.mul_pos hp₀ (Nat.sub_pos_of_lt hs), dvd_mul_right p _, hL,
    interval hM hK hT hP hw hp₀ hp h hn₁ hn₂ hL⟩

end DecimalFixedPoint.Counting
