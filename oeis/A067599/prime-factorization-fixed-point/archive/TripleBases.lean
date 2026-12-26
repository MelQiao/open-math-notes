import HitPowers
import Mathlib.Data.Nat.Squarefree

/-! # Independence of three squarefree decimal coefficients -/

namespace DecimalFixedPoint.Triple

structure Marked (A : ℕ) : Prop where
  free : Squarefree A
  odd : ¬2 ∣ A
  three : 3 ∣ A

theorem Marked.pos {A : ℕ} (ha : Marked A) : 0 < A := by
  by_contra! h
  exact ha.odd (by rw [Nat.eq_zero_of_le_zero h]; exact dvd_zero _)

variable {A B C i j k l t : ℕ}

private theorem bits {a b c : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hne : a ≠ b) (hs : j+k+l = t+t+t)
    (he : j*a+k*b+l*c = t*a+t*b+t*c) : j = t ∨ k = t := by
  have h : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 := by omega
  have h' : c = 0 ∨ c = 1 := by omega
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases h' with rfl|rfl <;>
    simp only [mul_zero,mul_one] at he <;> omega

private theorem either (ha : Marked A) (hb : Marked B) (hc : Marked C)
    (hne : A ≠ B) (hs : j+k+l = t+t+t)
    (he : ∀ p, j*A.factorization p+k*B.factorization p+l*C.factorization p =
      t*A.factorization p+t*B.factorization p+t*C.factorization p) : j = t ∨ k = t := by
  by_contra h
  apply hne
  apply Nat.eq_of_factorization_eq ha.pos.ne' hb.pos.ne'
  intro p
  by_contra h'
  exact h (bits ((Nat.squarefree_iff_factorization_le_one ha.pos.ne').mp ha.free p)
    ((Nat.squarefree_iff_factorization_le_one hb.pos.ne').mp hb.free p)
    ((Nat.squarefree_iff_factorization_le_one hc.pos.ne').mp hc.free p) h' hs (he p))

def word (A B C i j k l : ℕ) := 10^i*A^j*B^k*C^l

private theorem valuation (ha : Marked A) (hb : Marked B) (hc : Marked C)
    (p : ℕ) : (word A B C i j k l).factorization p =
    i*(10:ℕ).factorization p + j*A.factorization p+k*B.factorization p+l*C.factorization p := by
  have hA := ha.pos
  have hB := hb.pos
  have hC := hc.pos
  unfold word
  rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]

theorem independent (ha : Marked A) (hb : Marked B) (hc : Marked C)
    (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C)
    (h : word A B C i j k l = word A B C t t t t) :
    i = t ∧ j = t ∧ k = t ∧ l = t := by
  have he (p : ℕ) := congrArg (fun n : ℕ => n.factorization p) h
  simp only [valuation ha hb hc] at he
  have h2 := he 2
  rw [Nat.factorization_eq_zero_of_not_dvd ha.odd,
      Nat.factorization_eq_zero_of_not_dvd hb.odd,
      Nat.factorization_eq_zero_of_not_dvd hc.odd,
      Nat.factorization_eq_one_of_squarefree (show Squarefree 10 by decide +kernel)
        (show Nat.Prime 2 by decide) (by decide)] at h2
  have hi : i = t := by simpa using h2
  subst i
  have hv (p : ℕ) : j*A.factorization p+k*B.factorization p+l*C.factorization p =
      t*A.factorization p+t*B.factorization p+t*C.factorization p := by
    have := he p
    omega
  have hs := hv 3
  have ht : Nat.Prime 3 := by decide
  rw [Nat.factorization_eq_one_of_squarefree ha.free ht ha.three,
      Nat.factorization_eq_one_of_squarefree hb.free ht hb.three,
      Nat.factorization_eq_one_of_squarefree hc.free ht hc.three] at hs
  simp only [mul_one] at hs
  have h₁ := either ha hb hc hab hs hv
  have h₂ : j = t ∨ l = t := either (l := k) ha hc hb hac (by omega) (fun p => by
    have := hv p
    omega)
  have h₃ : k = t ∨ l = t := either (l := j) hb hc ha hbc (by omega) (fun p => by
    have := hv p
    omega)
  omega

end DecimalFixedPoint.Triple
