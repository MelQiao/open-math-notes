import NormEquation
import Mathlib.Data.Nat.Squarefree

/-! # A single root cannot carry the square of the prefix at ordinary gaps -/

namespace DecimalFixedPoint.NormWheel

open DecimalFixedPoint.Affine

variable {M A T x y a b z i : ℕ}

theorem remove_ten (hg : Good M) (hm : 2200<M) (hl : 100*A<M)
    (hx : 0 < x) (hy : 0 < y) (hz : z=1 ∨ z=10)
    (hs : x+y=z*T*(M+100)) (hp : x*y=z*M^2*A) (hd : M^2 ∣ x) :
    ∃ a b : ℕ, 0<a ∧ 0<b ∧ 100*(a*b)<M ∧ M^2*a+b=T*(M+100) := by
  have hz' : 0 < z := by omega
  have hsq : Squarefree z := by rcases hz with rfl|rfl <;> decide +kernel
  have h₁ : z ∣ x+y := by rw [hs]; exact ⟨_,mul_assoc _ _ _⟩
  have h₂ : z ∣ x*y := by rw [hp]; exact ⟨_,mul_assoc _ _ _⟩
  have h₃ : z ∣ x := by
    apply (hsq.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    apply (Nat.dvd_add_iff_left h₂).mpr
    rw [sq,← mul_add]
    exact dvd_mul_of_dvd_right h₁ _
  have h₄ := (Nat.dvd_add_iff_right h₃).mpr h₁
  have hco : M.Coprime z := hg.unit_ten.of_dvd_right (by rcases hz with rfl|rfl <;> decide)
  obtain ⟨a,ha⟩ := (hco.pow_left 2).mul_dvd_of_dvd_of_dvd hd h₃
  obtain ⟨b,hb⟩ := h₄
  have h : z*(a*b)=A := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<z*M^2 from Nat.mul_pos hz' (pow_pos (by omega) 2))
    rw [ha,hb] at hp
    linear_combination hp
  refine ⟨a,b,?_,?_,?_,?_⟩
  · exact Nat.pos_of_ne_zero (by intro he; simp [he,ha] at hx)
  · exact Nat.pos_of_ne_zero (by intro he; simp [he,hb] at hy)
  · have := Nat.le_mul_of_pos_left (a*b) hz'
    omega
  apply Nat.eq_of_mul_eq_mul_left hz'
  rw [ha,hb] at hs
  linear_combination hs

theorem single_root (hg : Good M) (hm : 2200<M) (hl : 100*A<M)
    (hx : 0 < x) (hy : 0 < y)
    (hs : x+y=10^(i%2)*10^(i/2)*(M+100)) (hp : x*y=10^(i%2)*M^2*A)
    (hd : M^2 ∣ x) :
    3 ≤ i/2 ∧ ∃ b c X : ℕ, 0<b ∧ 0<c ∧ b*c ≤ 100 ∧ b.gcd 100=c.gcd 100 ∧
      Matches b c (i/2+2) X := by
  have hz : 10^(i%2)=1 ∨ 10^(i%2)=10 := by
    rcases (show i%2=0 ∨ i%2=1 by omega) with h|h <;> simp [h]
  obtain ⟨a,b,ha,hb,h₁,h₂⟩ := remove_ten hg hm hl hx hy hz hs hp hd
  obtain ⟨hj,c,hc,hs',he⟩ := norm_equation hm ha hb h₁ h₂
  exact ⟨hj,b,c,_,hb,hc,hs',norm_match hm hg hc hs' he⟩

end DecimalFixedPoint.NormWheel
