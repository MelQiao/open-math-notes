import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integer points with bounded spread, in layers of a double cone -/

namespace DecimalFixedPoint.Sparse

open Finset

abbrev Point := Σ _ : ℕ, Fin 3 → ℕ

def hex (r : ℕ) : Finset (Fin 3 → ℕ) :=
  Fintype.piFinset (fun _ : Fin 3 => range (r+1)) \
    Fintype.piFinset (fun _ : Fin 3 => Icc 1 r)

theorem hex_spec {v : Fin 3 → ℕ} {r : ℕ} (hv : v ∈ hex r) :
    (∀ i, v i ≤ r) ∧ ∃ i, v i=0 := by
  simp only [hex,mem_sdiff,Fintype.mem_piFinset,mem_range,mem_Icc] at hv
  refine ⟨fun i => Nat.le_of_lt_succ (hv.1 i),?_⟩
  by_contra! h
  exact hv.2 (fun i => ⟨Nat.one_le_iff_ne_zero.mpr (h i), Nat.le_of_lt_succ (hv.1 i)⟩)

theorem hex_card (r : ℕ) : (hex r).card=3*r^2+3*r+1 := by
  have hs : Fintype.piFinset (fun _ : Fin 3 => Icc 1 r) ⊆
      Fintype.piFinset (fun _ : Fin 3 => range (r+1)) := by
    intro v hv
    exact Fintype.mem_piFinset.mpr (fun i => mem_range.mpr (Nat.lt_succ_of_le
      (mem_Icc.mp (Fintype.mem_piFinset.mp hv i)).2))
  unfold hex
  rw [card_sdiff_of_subset hs,Fintype.card_piFinset,Fintype.card_piFinset]
  simp only [card_range,Nat.card_Icc,Nat.add_sub_cancel,prod_const,card_univ,Fintype.card_fin]
  rw [show (r+1)^3=3*r^2+3*r+1+r^3 by ring,Nat.add_sub_cancel]

private theorem lower (n : ℕ) : 3*n^2 ≤ 4*(hex (n/2)).card := by
  rw [hex_card]
  have hn : n≤2*(n/2)+1 := by omega
  nlinarith only [Nat.pow_le_pow_left hn 2]

def radius (L R K i : ℕ) := (R+2*L*min i (2*K-i))/2

def cone (L R K : ℕ) : Finset Point :=
  (range (2*K+1)).sigma (fun i => hex (radius L R K i))

variable {L R K : ℕ}

private theorem sum_levels (f : ℕ → ℕ) (k : ℕ) :
    (∑ i ∈ range (2*k+1), f (min i (2*k-i))) =
      2*(∑ i ∈ range k, f i)+f k := by
  rw [show 2*k+1=k+1+k by omega,sum_range_add]
  have hl : (∑ i ∈ range (k+1), f (min i (2*k-i)))=∑ i ∈ range (k+1), f i := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [min_eq_left (by omega)]
  have hr : (∑ i ∈ range k, f (min (k+1+i) (2*k-(k+1+i))))=∑ i ∈ range k, f i := by
    rw [← sum_range_reflect f k]
    apply sum_congr rfl
    intro i _
    rw [min_eq_right (by omega),show 2*k-(k+1+i)=k-1-i by omega]
  rw [hl,hr,sum_range_succ]
  omega

private theorem total (L R K : ℕ) :
    (cone L R K).card =
      2*(∑ i ∈ range K,(hex ((R+2*L*i)/2)).card)+(hex ((R+2*L*K)/2)).card := by
  unfold cone radius
  rw [card_sigma]
  exact sum_levels (fun i => (hex ((R+2*L*i)/2)).card) K

/-- A discrete trapezoidal estimate with no asymptotic loss. -/
theorem cone_large (hr : R<2*L) (K : ℕ) : (R+2*L*K)^3 ≤ 4*L*(cone L R K).card := by
  induction K with
  | zero =>
    rw [total]
    simp only [range_zero,sum_empty,mul_zero,zero_add,add_zero]
    nlinarith only [Nat.mul_le_mul_right (R^2) hr.le,
      Nat.mul_le_mul_left L (lower R),Nat.zero_le (L*R^2)]
  | succ k ih =>
    have hc : (cone L R (k+1)).card=(cone L R k).card+
        (hex ((R+2*L*k)/2)).card+(hex ((R+2*L*(k+1))/2)).card := by
      rw [total,total,sum_range_succ]
      omega
    rw [hc]
    nlinarith only [ih,Nat.mul_le_mul_left L (lower (R+2*L*k)),
      Nat.mul_le_mul_left L (lower (R+2*L*(k+1))),Nat.zero_le (L^3)]

theorem cone_width {v w : Point} (hv : v ∈ cone L R K) (hw : w ∈ cone L R K)
    (hz : w.1≤v.1) :
    (v.1-w.1)*L+radius L R K v.1+radius L R K w.1 ≤ R+2*L*K := by
  have hi := mem_range.mp (mem_sigma.mp hv).1
  have hj := mem_range.mp (mem_sigma.mp hw).1
  have ha : v.1+min v.1 (2*K-v.1) ≤ 2*K := by omega
  have hb := min_le_left w.1 (2*K-w.1)
  have h₁ := Nat.mul_le_mul_left (2*L) ha
  have h₂ := Nat.mul_le_mul_left (2*L) hb
  rw [mul_add] at h₁
  unfold radius
  rw [Nat.sub_mul,mul_comm v.1 L,mul_comm w.1 L]
  rw [mul_assoc,mul_assoc,mul_assoc] at h₁
  rw [mul_assoc,mul_assoc] at h₂
  rw [mul_left_comm L 2 K] at h₁
  have := Nat.mul_le_mul_left L hz
  rw [mul_assoc 2 L (min _ _),mul_assoc 2 L (min _ _),mul_assoc 2 L K]
  omega

end DecimalFixedPoint.Sparse
