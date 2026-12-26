import DenominatorPower

/-!
# A prime inside the denominator

When 10 has order p-1 and its (p-1)-st power lifts to 1 mod p^2,
two denominators divisible by p giving a further p in the quotient
must have the same coefficient mod p^2 if they agree mod p.
-/

namespace DecimalFixedPoint.Progression

open OeisA67599

private theorem twice {m d p : ℕ} (hd : fits m d)
    (hb : p ∣ m-10) (ht : p ∣ term m d) :
    p*p ∣ a m * 10^(d+1)+1 := by
  rw [show a m * 10^(d+1) = 10*a m*10^d by ring, ← Nat.mul_div_cancel' hd]
  exact Nat.mul_dvd_mul hb ht

theorem shared_lift {m n p d f : ℕ} (hp : p.Prime) (ho : orderOf (10 : ZMod p) = p-1)
    (hw : (10 : ZMod (p*p))^(p-1) = 1)
    (hd : fits m d) (hf : fits n f) (hb : p ∣ m-10) (hc : p ∣ n-10)
    (ht : p ∣ term m d) (hu : p ∣ term n f) (he : a m ≡ a n [MOD p]) :
    a m ≡ a n [MOD p*p] := by
  have h10 := ((coprime hd).of_dvd_right hb).symm
  have hm := Nat.modEq_zero_iff_dvd.mpr (term_hit hf hu)
  have hh := ((he.mul_right (10^(f+1))).add_right 1).trans hm
  have hi := (hit_orbit hp (hp.coprime_iff_not_dvd.mp h10)
    (term_hit hd ht) (f+1)).mp (Nat.modEq_zero_iff_dvd.mp hh)
  rw [ho] at hi
  have hx : 10^(f+1) ≡ 10^(d+1) [MOD p*p] := by
    have hfin : IsOfFinOrder (10 : ZMod (p*p)) := isOfFinOrder_iff_pow_eq_one.mpr
      ⟨p-1,by have := hp.one_lt; omega,hw⟩
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      hfin.pow_eq_pow_iff_modEq]
    exact hi.of_dvd (orderOf_dvd_iff_pow_eq_one.mpr hw)
  have h1 := Nat.modEq_zero_iff_dvd.mpr (twice hd hb ht)
  have h2 := Nat.modEq_zero_iff_dvd.mpr (twice hf hc hu)
  have h3 := (Nat.ModEq.add_right_cancel' 1 (h1.trans h2.symm)).trans (hx.mul_left (a n))
  exact Nat.ModEq.cancel_right_of_coprime ((h10.mul_left h10).pow_right (d+1)) h3

theorem giant_unique {m n p d f U V G H : ℕ}
    (hp : p.Prime) (ho : orderOf (10 : ZMod p) = p-1)
    (hw : (10 : ZMod (p*p))^(p-1) = 1)
    (hd : fits m d) (hf : fits n f)
    (hb : m-10 = U*p) (hc : n-10 = V*p)
    (ht : p ∣ term m d) (hu : p ∣ term n f) (hg : p.Coprime G)
    (h1 : G*a m = H+10*(m-10)) (h2 : G*a n = H+10*(n-10)) :
    U ≡ V [MOD p] := by
  have hb' : p ∣ m-10 := hb.symm ▸ dvd_mul_left _ _
  have hc' : p ∣ n-10 := hc.symm ▸ dvd_mul_left _ _
  have h10 := ((coprime hd).of_dvd_right hb').symm
  have he : a m ≡ a n [MOD p] := by
    apply Nat.ModEq.cancel_left_of_coprime hg
    rw [h1,h2]
    exact ((((Nat.modEq_zero_iff_dvd.mpr hb').trans
      (Nat.modEq_zero_iff_dvd.mpr hc').symm).mul_left 10).add_left H)
  have h := (shared_lift hp ho hw hd hf hb' hc' ht hu he).mul_left G
  rw [h1,h2,hb,hc] at h
  have h' := Nat.ModEq.cancel_left_of_coprime (h10.mul_left h10)
    (Nat.ModEq.add_left_cancel' H h)
  rw [mul_comm U,mul_comm V] at h'
  exact Nat.ModEq.mul_left_cancel' hp.ne_zero h'

end DecimalFixedPoint.Progression
