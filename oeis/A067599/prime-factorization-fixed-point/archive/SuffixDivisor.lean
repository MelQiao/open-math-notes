import SuffixCost
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Lemmas

/-! # A common divisor test using two small coefficients and an index -/

namespace DecimalFixedPoint.Fiber

open Finset

/-- The affine congruence for p can be multiplied by a short linear
polynomial. If the resulting quadratic identity is small, it is exact. -/
theorem short_divisor {V L M p u a b c d i m r : ℤ}
    (hx : m*r=M*p+L*i) (hp : V ∣ r-(p+u*i)) (hv : V ∣ L)
    (hu : IsCoprime V (M*p))
    (hc : V ∣ M*p*c+p*a+u*M*b) (hd : V ∣ M*p*d+u*a)
    (hs : (m*(-b+c*i+d*i^2)+(M*b+a*i)).natAbs < V.natAbs) :
    m ∣ M*(b*L-a*p) := by
  have h1 : V ∣ M*p-m*(p+u*i) := by
    rw [show M*p-m*(p+u*i) = m*(r-(p+u*i))-L*i by rw [mul_sub m r,hx];ring]
    exact dvd_sub (dvd_mul_of_dvd_right hp _) (dvd_mul_of_dvd_left hv _)
  have h2 : V ∣ M*p*(m*(-b+c*i+d*i^2)+(M*b+a*i)) := by
    rw [show M*p*(m*(-b+c*i+d*i^2)+(M*b+a*i)) =
      m*((M*p*c+p*a+u*M*b)*i+(M*p*d+u*a)*i^2)+(M*p-m*(p+u*i))*(M*b+a*i) by ring]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left hc _)
      (dvd_mul_of_dvd_left hd _)) _) (dvd_mul_of_dvd_left h1 _)
  have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hu.dvd_of_dvd_mul_left h2) hs
  refine ⟨-L*(-b+c*i+d*i^2)-a*r,?_⟩
  rw [show M*(b*L-a*p)=L*(M*b+a*i)-a*(M*p+L*i) by ring,
    ← hx,eq_neg_of_add_eq_zero_right he]
  ring

private theorem close_gcd {i j B L x m n : ℕ} (hi : i < j) (hj : j ≤ B)
    (hm : m ∣ x+L*i) (hn : n ∣ x+L*j) (hc : m.Coprime L) :
    m.gcd n ≤ B := by
  have h1 := (Nat.gcd_dvd_left m n).trans hm
  have h2 := (Nat.gcd_dvd_right m n).trans hn
  have h3 := Nat.dvd_sub h2 h1
  rw [Nat.add_sub_add_left,← Nat.mul_sub] at h3
  have h4 := (hc.of_dvd_left (Nat.gcd_dvd_left m n)).dvd_of_dvd_mul_left h3
  exact (Nat.le_of_dvd (by omega) h4).trans (by omega)

/-- If 0 and four positive indices all survive, the common nonzero
integer must pay for the other four prefixes up to ten pairwise losses. -/
theorem five_cost {S : Finset ℕ} {M : ℕ → ℕ} {x L B Y T : ℕ}
    (h0 : 0 ∈ S) (hs : S.card = 5) (hp : 0 < M 0) (ht : 0 < T)
    (hb : ∀ i ∈ S, i ≤ B) (hc : ∀ i ∈ S, (M i).Coprime L)
    (hx : ∀ i ∈ S, M i ∣ x+L*i) (hd : ∀ i ∈ S, M i ∣ M 0*T)
    (hy : ∀ i ∈ S, i ≠ 0 → Y ≤ M i) : Y^4 ≤ T*B^10 := by
  have hg (i) (hi : i ∈ S) (j) (hj : j ∈ S) (h : i ≠ j) :
      (M i).gcd (M j) ≤ B := by
    rcases lt_or_gt_of_ne h with h|h
    · exact close_gcd h (hb j hj) (hx i hi) (hx j hj) (hc i hi)
    · rw [Nat.gcd_comm]
      exact close_gcd h (hb i hi) (hx j hj) (hx i hi) (hc j hj)
  have hh := product_cost S M (Nat.mul_pos hp ht) hd hg
  rw [hs,show Nat.choose 5 2 = 10 by decide,mul_assoc,← mul_prod_erase S M h0] at hh
  have he : (S.erase 0).card = 4 := by rw [card_erase_of_mem h0,hs]
  refine le_trans ?_ (Nat.le_of_mul_le_mul_left hh hp)
  rw [← he,← prod_const]
  exact prod_le_prod' fun i hi => hy i (mem_erase.mp hi).2 (mem_erase.mp hi).1

#print axioms short_divisor
#print axioms five_cost

end DecimalFixedPoint.Fiber
