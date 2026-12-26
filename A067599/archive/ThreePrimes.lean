import TripleFinish
import TripleCheck
import Powerful
import TriFamilies

/-!
# Reducing the full three-prime case to three explicit primality questions

The fact that the last exponent must be one is also the H2 branch of
https://github.com/lefttosolve2/open-math-agents/pull/24773 .
Here the two searches for an earlier exponent one are combined with the
unrestricted theorem excluding powerful fixed points.
-/

namespace DecimalFixedPoint

open OeisA67599

variable {p r q u v w : ℕ}

theorem three_last (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (hl : p < r) (ht : r < q) (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w)
    (ha : a (p^u*r^v*q^w) = p^u*r^v*q^w) : w = 1 := by
  have hn : 2 ≤ p^u*r^v*q^w :=
    (((hp.two_le.trans (Nat.le_self_pow (by omega) p)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hr.pos _))).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hq.pos _)))
  exact ThreeEnd.last_of_once ThreeEnd.first ThreeEnd.middle hp hr hq hl ht hu hv hw ha
    (prime_once hn ha)

/-- The branches are distinguished by (v = 1), (u,v) = (1,2), and the remaining
cases. The last branch is completely parametrized by the 389 progressions. -/
theorem three_iff (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (hl : p < r) (ht : r < q) (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) :
    a (p^u*r^v*q^w) = p^u*r^v*q^w ↔ w = 1 ∧
      ((v = 1 ∧ 2 ≤ u ∧ p^u < 10^10 ∧
          (p^u*r-10)*(p^u*q-100*shift q) = Triple.target (p^u) (shift r) (shift q)) ∨
       (u = 1 ∧ v = 2 ∧ p*r^2 < 10^14 ∧
          (p*r^2-10)*q = 10*a (p*r^2)*shift q+1) ∨
       (2 ≤ v ∧ (2 ≤ u ∨ 3 ≤ v) ∧
          ∃ x ∈ Tri.catalogue.live, x.p = p ∧ x.u = u ∧ x.r = r ∧ x.v = v ∧
            ∃ i, q = x.term i)) := by
  have hx : ∀ z ∈ (p^u).primeFactors, z < r := by
    intro z hz
    have hz' := Nat.prime_of_mem_primeFactors hz
    exact ((Nat.prime_dvd_prime_iff_eq hz' hp).mp
      (hz'.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hz))).trans_lt hl
  have hy : ∀ z ∈ (p*r^2).primeFactors, z < q := by
    intro z hz
    have hz' := Nat.prime_of_mem_primeFactors hz
    rcases hz'.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hz) with hd | hd
    · exact ((Nat.prime_dvd_prime_iff_eq hz' hp).mp hd).trans_lt (hl.trans ht)
    · exact ((Nat.prime_dvd_prime_iff_eq hz' hr).mp (hz'.dvd_of_dvd_pow hd)).trans_lt ht
  have he := Triple.two_last_iff (hp.two_le.trans (Nat.le_self_pow (by omega) p)) hr hq ht hx
  have hf := last_prime_iff
    (hp.two_le.trans (Nat.le_mul_of_pos_right p (pow_pos hr.pos 2))) hq hy
  constructor
  · intro ha
    have hw' := three_last hp hr hq hl ht hu hv hw ha
    subst w
    rw [pow_one q] at ha
    refine ⟨rfl,?_⟩
    rcases hv.eq_or_lt with h | h
    · subst v
      rw [pow_one r] at ha
      obtain ⟨h₁,_,_,_,_,h₂⟩ := Triple.first_power hp hr hq hl ht hu ha
      exact .inl ⟨rfl,h₁,h₂,he.mp ha⟩
    by_cases h' : 2 ≤ u ∨ 3 ≤ v
    · exact .inr (.inr ⟨h,h',(Tri.classify hp hr hq hl ht hu h h').mp ha⟩)
    have hm := three_prefix_lt hp hr hq hl ht hu h ha
    have hu' : u = 1 := by omega
    have hv' : v = 2 := by omega
    rw [hu',hv',pow_one] at ha hm
    exact .inr (.inl ⟨hu',hv',hm,hf.mp ha⟩)
  · rintro ⟨rfl,h⟩
    rw [pow_one q]
    rcases h with ⟨rfl,_,_,h⟩ | ⟨rfl,rfl,_,h⟩ | ⟨h,h',hh⟩
    · rw [pow_one r]
      exact he.mpr h
    · rw [pow_one p]
      exact hf.mpr h
    · exact (Tri.classify hp hr hq hl ht hu h h').mpr hh

end DecimalFixedPoint
