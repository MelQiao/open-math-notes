import GiantLift
import NinePrefix

/-!
# The two residue tests when the large prime part r divides the order

If p = 1 + b*r, the coefficient modulo p can be expressed without r.
The equation below is written with denominators cleared, so it uses
only natural numbers and rings.
-/

namespace DecimalFixedPoint.Progression

open OeisA67599

theorem giant_coefficient {m d p r b G H U V D : ℕ}
    (hp : p.Prime) (he : p = 1+b*r)
    (hb : m-10 = U*(2*V*r+1))
    (hw : G*a m = H+10*(m-10))
    (hd : fits m d) (ht : p ∣ term m d)
    (hi : D ∣ (p-1)/orderOf (10 : ZMod p)) :
    ∃ z w : ZMod p, z^D = 10 ∧
      (b : ZMod p)*G*w^D + b*(H+10*U) = 20*U*V := by
  obtain ⟨z,w,hz,hw'⟩ := hit_index hd hp ht hi
  have hc : b*(G*a m)+20*U*V = b*(H+10*U)+20*U*V*p := by
    rw [hw,hb,he]
    ring
  have hc' := congrArg (fun v : ℕ => (v : ZMod p)) hc
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_self,mul_zero,
    add_zero] at hc'
  refine ⟨z,w,hz,?_⟩
  rw [hw', ← hc']
  ring

/-- A nonexceptional prime occurring exactly once in b cannot cancel
from the denominator of the rational coefficient. -/
theorem giant_uncancelled {b G H U V q : ℕ} (hq : q.Prime)
    (hb : q ∣ b) (h2 : ¬q*q ∣ b) (hc : ¬q ∣ 20*G*U*V)
    (hpos : 20*U*V ≤ b*(H+10*U)) :
    q ∣ b*G ∧ ¬q*q ∣ b*G ∧ ¬q ∣ b*(H+10*U)-20*U*V := by
  have hg : ¬q ∣ G := fun h => hc (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h 20) U) V)
  refine ⟨dvd_mul_of_dvd_left hb G, fun h => h2 ?_, fun h => hc ?_⟩
  · have hcop := hq.coprime_iff_not_dvd.mpr hg
    exact (hcop.mul_left hcop).dvd_of_dvd_mul_right h
  · have hdiv := Nat.dvd_sub (dvd_mul_of_dvd_left hb (H+10*U)) h
    rw [Nat.sub_sub_self hpos] at hdiv
    rw [show 20*G*U*V = 20*U*V*G by ring]
    exact dvd_mul_of_dvd_left hdiv _

end DecimalFixedPoint.Progression
