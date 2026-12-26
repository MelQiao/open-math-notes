import Reduction
import Mathlib.FieldTheory.Finite.Basic

/-!
# The exact progression for every possible prefix

For a fixed cofactor m, divisibility of 10 a(m) 10^d + 1 by m - 10 is
either impossible or picks a single residue class of d. The step is the
multiplicative order of 10 modulo m - 10. This says nothing about primality
of an individual quotient.
-/

namespace DecimalFixedPoint

open OeisA67599

namespace Progression

def fits (m d : ℕ) : Prop := m - 10 ∣ 10 * a m * 10^d + 1

def term (m d : ℕ) : ℕ := (10 * a m * 10^d + 1) / (m - 10)

noncomputable def period (m : ℕ) : ℕ := orderOf (10 : ZMod (m - 10))

private theorem power {m k : ℕ} :
    period m ∣ k ↔ 10^k ≡ 1 [MOD m-10] := by
  rw [period, orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_natCast_iff]
  simp

theorem coprime {m d : ℕ} (hd : fits m d) : Nat.Coprime 10 (m-10) := by
  apply Nat.Coprime.coprime_dvd_right hd
  rw [show 10 * a m * 10^d + 1 = 1 + a m * 10^d * 10 by ring]
  exact (Nat.coprime_add_mul_right_right _ _ _).mpr (Nat.coprime_one_right _)

theorem period_bounds {m d : ℕ} (hd : fits m d) :
    0 < period m ∧ period m ≤ m-10 := by
  have hm : 0 < m-10 := Nat.pos_of_dvd_of_pos hd (by positivity)
  have hv := Nat.totient_pos.mpr hm
  have hw : period m ∣ (m-10).totient := power.mpr (Nat.ModEq.pow_totient (coprime hd))
  exact ⟨Nat.pos_of_dvd_of_pos hw hv,(Nat.le_of_dvd hv hw).trans (Nat.totient_le _)⟩

private theorem along {m d k : ℕ} (hd : fits m d) :
    fits m (d+k) ↔ period m ∣ k := by
  have v := (Nat.modEq_zero_iff_dvd.mpr hd).mul_right (10^k)
  rw [Nat.add_mul,one_mul,zero_mul,mul_assoc,← pow_add] at v
  rw [fits,← Nat.modEq_zero_iff_dvd,power]
  constructor
  · intro h
    exact Nat.ModEq.add_left_cancel' _ (v.trans h.symm)
  · intro h
    exact (h.symm.add_left _).trans v

/-- Once a single width works, this gives every other width in either direction. -/
theorem fits_iff {m d e : ℕ} (hd : fits m d) :
    fits m e ↔ d ≡ e [MOD period m] := by
  rcases le_total d e with h | h
  · rw [Nat.modEq_iff_dvd' h,← along hd,Nat.add_sub_of_le h]
  constructor
  · intro he
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' h,← along he,Nat.add_sub_of_le h]
    exact hd
  · intro hmod
    have hk := (Nat.modEq_iff_dvd' h).mp hmod.symm
    have hv := power.mp hk
    have ht := hv.mul_left (10 * a m * 10^e)
    rw [mul_one,mul_assoc,← pow_add,Nat.add_sub_of_le h] at ht
    exact Nat.modEq_zero_iff_dvd.mp
      ((ht.symm.add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr hd))

theorem first {m d : ℕ} (hd : fits m d) (hp : 1 ≤ d) :
    ∃ r t : ℕ, 1 ≤ r ∧ r ≤ period m ∧ fits m r ∧ d = r + period m*t := by
  let h := period m
  let r := (d-1) % h + 1
  let t := (d-1) / h
  have hm : (d-1)%h < h := Nat.mod_lt _ (period_bounds hd).1
  have he : d = r+h*t := by
    have := Nat.mod_add_div (d-1) h
    unfold r t
    omega
  refine ⟨r,t, Nat.succ_pos _,hm, (fits_iff hd).mpr ?_,he⟩
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd' (show r ≤ d by omega),he,Nat.add_sub_cancel_left]
  exact dvd_mul_right _ _

theorem digits {m d : ℕ} (hd : fits m d) (hp : 1 ≤ d)
    (hlo : 10*a m+10 < m) (hhi : m ≤ 100*a m+10) :
    (Nat.digits 10 (term m d)).length = d := by
  have he : (m-10)*term m d = 10*a m*10^d+1 := Nat.mul_div_cancel' hd
  have lo : 10^(d-1) ≤ term m d := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < m-10)
    have h := Nat.mul_le_mul_right (10^(d-1)) (show m-10 ≤ 10*(10*a m) by omega)
    rw [mul_comm 10 (10*a m),mul_assoc,← pow_succ',Nat.sub_add_cancel hp] at h
    omega
  have hi : term m d < 10^d := by
    apply Nat.lt_of_mul_lt_mul_left (a := m-10)
    have h := Nat.mul_le_mul_right (10^d) (show 10*a m+1 ≤ m-10 by omega)
    rw [Nat.succ_mul] at h
    have : 10 ≤ 10^d := Nat.pow_le_pow_right (by decide : 0 < 10) hp
    omega
  have hl := (Nat.lt_digits_length_iff (b := 10) (k := d-1) (by decide) _).mpr lo
  have hh := (Nat.digits_length_le_iff (b := 10) (k := d) (by decide) _).mpr hi
  omega

/-- Complete classification when the largest prime occurs once.
The cofactor may have any number of distinct primes and any exponents. -/
theorem fixed_iff {m q : ℕ} (hm : 2 ≤ m) (hq : q.Prime)
    (hmax : ∀ p ∈ m.primeFactors, p < q) :
    a (m*q) = m*q ↔ 10*a m+10 < m ∧ m ≤ 100*a m+10 ∧
      ∃ r t : ℕ, 1 ≤ r ∧ r ≤ period m ∧ fits m r ∧ q = term m (r + period m*t) := by
  rw [last_prime_iff hm hq hmax]
  constructor
  · intro he
    obtain ⟨hlo,hhi⟩ := prefix_range hq he
    let d := (Nat.digits 10 q).length
    have hd : fits m d := ⟨q,he.symm⟩
    have hp : 1 ≤ d :=
      (Nat.lt_digits_length_iff (b := 10) (k := 0) (by decide) q).mpr (by rw [pow_zero]; exact hq.pos)
    obtain ⟨r,t,hp',hr,he',heq⟩ := first hd hp
    refine ⟨hlo,hhi,r,t,hp',hr,he',?_⟩
    rw [← heq,term]
    exact (Nat.div_eq_of_eq_mul_right (by omega : 0 < m-10) he.symm).symm
  · rintro ⟨hlo,hhi,r,t,hp,_,hr,rfl⟩
    have hd : fits m (r+period m*t) := (along hr).mpr (dvd_mul_right _ _)
    rw [shift,digits hd (by omega) hlo hhi]
    exact Nat.mul_div_cancel' hd

/-- Each proper divisor of one term rules out an entire progression of lengths.
Using the product modulus avoids cancelling a nonunit denominator. -/
theorem composite_advance {m d k f : ℕ} (hd : fits m d)
    (hdiv : f ∣ term m d) (hf : 1 < f) (hs : f < term m d)
    (hk : 10^k ≡ 1 [MOD (m-10)*f]) :
    fits m (d+k) ∧ f ∣ term m (d+k) ∧ ¬(term m (d+k)).Prime := by
  have hd' : (m-10)*f ∣ 10*a m*10^d+1 := (Nat.dvd_div_iff_mul_dvd hd).mp hdiv
  have ht := (hk.mul_left (10*a m*10^d)).add_right 1
  rw [mul_assoc,← pow_add,mul_one] at ht
  have h := Nat.modEq_zero_iff_dvd.mp (ht.trans (Nat.modEq_zero_iff_dvd.mpr hd'))
  have hv : fits m (d+k) := dvd_trans (dvd_mul_right _ _) h
  have hq : f ∣ term m (d+k) := (Nat.dvd_div_iff_mul_dvd hv).mpr h
  have hle : term m d ≤ term m (d+k) :=
    Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.le_add_right d k))) _)
  refine ⟨hv,hq,fun hprime => ?_⟩
  rcases hprime.eq_one_or_self_of_dvd _ hq with h | h <;> omega

end Progression
end DecimalFixedPoint
