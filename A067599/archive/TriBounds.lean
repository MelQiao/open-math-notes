import Triple
import Progression
import TriScan

/-!
# Why the bounded search contains every feasible prefix in this case
-/

namespace DecimalFixedPoint.Tri
open OeisA67599

variable {p u r v m d : ℕ}

theorem scale_eq (hr : 0 < r) (hh : r < 100000) : scale r = shift r := by
  have digits (k : ℕ) (hl : 10^k ≤ r) (hu : r < 10^(k+1)) : shift r = 10^(k+1) := by
    have h₁ := (Nat.lt_digits_length_iff (b := 10) (k := k) (by decide) r).mpr hl
    have h₂ := (Nat.digits_length_le_iff (b := 10) (k := k+1) (by decide) r).mpr hu
    rw [shift,show (Nat.digits 10 r).length = k+1 by omega]
  unfold scale
  symm
  split
  · exact digits 0 hr (by omega)
  split
  · exact digits 1 (by omega) (by omega)
  split
  · exact digits 2 (by omega) (by omega)
  split
  · exact digits 3 (by omega) (by omega)
  · exact digits 4 (by omega) hh

theorem exp_eq (hu : 1 ≤ u) (hu' : u < 100) :
    (if u < 10 then 10 else 100 : ℕ) = shift u := by
  simpa only [scale,if_pos hu'] using scale_eq hu (show u < 100000 by omega)

theorem coeff_eq (hp : p.Prime) (hr : r.Prime) (hlt : p < r) (hr' : r < 100000)
    (hu : 1 ≤ u) (hu' : u ≤ 12) (hv : 2 ≤ v) (hv' : v ≤ 7) :
    coeff p u r v = 10*a (p^u*r^v) := by
  rw [coeff,scale_eq hr.pos hr',exp_eq hu (by omega),
    encode_pair hp hr hlt hu (show 1 ≤ v by omega)]
  change _ = 10*(((p*shift u+u)*shift r+r)*shift v+v)
  rw [shift_digit (show 0 < v by omega) (by omega)]

private theorem outer (hp : p.Prime) (hr : r.Prime) (hlt : p < r)
    (hu : 1 ≤ u) (hv : 2 ≤ v) (hf : Progression.fits (p^u*r^v) d) :
    3 ≤ p ∧ p ≠ 5 ∧ 7 ≤ r := by
  have hc := Progression.coprime hf
  have h (k : ℕ) (hk : 1 < k) (h₁ : k ∣ 10) (h₂ : k ∣ p^u*r^v) : False := by
    have hd := Nat.dvd_gcd h₁ (Nat.dvd_sub h₂ h₁)
    rw [hc.gcd_eq_one] at hd
    exact hk.not_ge (Nat.le_of_dvd (by decide) hd)
  have h₁ : p ∣ p^u*r^v := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have h₂ : r ∣ p^u*r^v := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have hp2 : p ≠ 2 := by
    intro he
    exact h p hp.one_lt (by rw [he]; decide) h₁
  have hp5 : p ≠ 5 := by
    intro he
    exact h p hp.one_lt (by rw [he]; decide) h₁
  have hr5 : r ≠ 5 := by
    intro he
    exact h r hr.one_lt (by rw [he]; decide) h₂
  have := hp.two_le
  have := hr.eq_two_or_odd
  omega

private theorem bounds (hp : p.Prime) (hr : r.Prime) (hlt : p < r) (hp' : 3 ≤ p) (hr' : 7 ≤ r)
    (hu : 1 ≤ u) (hv : 2 ≤ v) (hrep : 2 ≤ u ∨ 3 ≤ v)
    (hh : p^u*r^v ≤ 100*a (p^u*r^v)+10) :
    p ≤ 447 ∧ r < 100000 ∧ u ≤ 12 ∧ v ≤ 7 ∧ p^(u-1)*r^(v-1) ≤ budget u := by
  obtain ⟨h,hu100,hv100,hpr⟩ := Triple.shape hp hr hlt hu hv hh
  have hpr' := hpr.resolve_right (by omega)
  have hpu : p ≤ 447 := by
    by_contra! hbig
    have := Nat.mul_le_mul (show 448 ≤ p by omega) (show 448 ≤ r by omega)
    omega
  have hru : r < 100000 := by
    have := Nat.mul_le_mul_right r hp'
    omega
  have hc : p^(u-1)*r^(v-1) ≤ 2000*shift u*shift v := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp.pos hr.pos)
    calc
      _ = p^(u-1)*p^1 * (r^(v-1)*r^1) := by ring
      _ = p^u*r^v := by rw [Nat.pow_sub_mul_pow _ hu,
        Nat.pow_sub_mul_pow _ (show 1 ≤ v by omega)]
      _ ≤ 2000*(p*r)*shift u*shift v := h
      _ = _ := by ring
  have hsmall := hc.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _
    (shift_le_hundred hu100)) (shift_le_hundred hv100))
  have hv10 : v < 10 := by
    by_contra! hbig
    have h' := (Nat.pow_le_pow_left hr' 9).trans (Nat.pow_le_pow_right
      (by omega : 0 < r) (show 9 ≤ v-1 by omega))
    have := h'.trans (Nat.le_mul_of_pos_left _ (pow_pos hp.pos (u-1)))
    omega
  rw [shift_digit (by omega : 0 < v) hv10] at hc
  have ht := hc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (shift_le_hundred hu100)))
  have hu12 : u ≤ 12 := by
    by_contra! hbig
    have h₁ := (Nat.pow_le_pow_left hp' 12).trans (Nat.pow_le_pow_right
      hp.pos (show 12 ≤ u-1 by omega))
    have h₂ := hr'.trans (Nat.le_self_pow (by omega : v-1 ≠ 0) r)
    have := Nat.mul_le_mul h₁ h₂
    omega
  have hv7 : v ≤ 7 := by
    by_contra! hbig
    have h₁ := (Nat.pow_le_pow_left hr' 7).trans (Nat.pow_le_pow_right
      hr.pos (show 7 ≤ v-1 by omega))
    by_cases hu10 : u < 10
    · rw [shift_digit hu hu10] at hc
      have := h₁.trans (Nat.le_mul_of_pos_left _ (pow_pos hp.pos (u-1)))
      omega
    have h₂ := hp'.trans (Nat.le_self_pow (by omega : u-1 ≠ 0) p)
    have := Nat.mul_le_mul h₂ h₁
    omega
  refine ⟨hpu,hru,hu12,hv7,?_⟩
  rw [budget,exp_eq hu hu100]
  omega

private theorem filters {c b : ℕ} (hd : b ∣ c*10^d+1) :
    b.gcd c = 1 ∧ (c+1)%b.gcd 9 = 0 := by
  constructor
  · have hc : Nat.Coprime c (c*10^d+1) := by
      rw [Nat.add_comm,Nat.mul_comm c]
      exact (Nat.coprime_add_mul_right_right _ _ _).mpr (Nat.coprime_one_right _)
    exact (Nat.Coprime.coprime_dvd_right hd hc).symm.gcd_eq_one
  · have h : 10 ≡ 1 [MOD 9] := by decide
    have h₀ := ((h.of_dvd (Nat.gcd_dvd_right b 9)).pow d).mul_left c
    rw [one_pow,mul_one] at h₀
    exact Nat.mod_eq_zero_of_dvd (((h₀.add_right 1).dvd_iff (dvd_refl _)).mp
      (dvd_trans (Nat.gcd_dvd_left b _) hd))

theorem lookup {t : Tree} (hs : (scan t).accept = true)
    (hp : p.Prime) (hr : r.Prime) (hpr : p < r)
    (hu : 1 ≤ u) (hv : 2 ≤ v) (hrep : 2 ≤ u ∨ 3 ≤ v)
    (hlo : 10*a (p^u*r^v)+10 < p^u*r^v) (hhi : p^u*r^v ≤ 100*a (p^u*r^v)+10)
    (hd : Progression.fits (p^u*r^v) d) :
    ∃ w ∈ t.rows, w.x.p = p ∧ w.x.u = u ∧ w.x.r = r ∧ w.x.v = v := by
  obtain ⟨hp3,hp5,hr7⟩ := outer hp hr hpr hu hv hd
  obtain ⟨hp',hr',hu',hv',hcut⟩ := bounds hp hr hpr hp3 hr7 hu hv hrep hhi
  have he := coeff_eq hp hr hpr hr' hu hu' hv hv'
  rw [Progression.fits,← he] at hd
  obtain ⟨hg,h9⟩ := filters hd
  have h := scan_sound hs hp hr hpr hp3 hp5 hp' hr7 hr' hu hu' hv hv' hrep hcut
    (by omega) (by omega) hg h9
  exact found h (by omega) hd

end DecimalFixedPoint.Tri
