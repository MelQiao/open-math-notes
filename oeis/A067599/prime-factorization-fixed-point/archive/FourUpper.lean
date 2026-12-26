import FourHighBound
import FourHighSound

/-! # Every high-exponent fixed point is detected by the modular search -/

namespace DecimalFixedPoint.Four
open DecimalFixedPoint.Uniform

variable {p r s q u v z w : ℕ}

private theorem last {x y a : ℕ} (h : y < a) :
    (x*a+y)%a=y ∧ (x*a+y)/a=x := by
  constructor
  · rw [add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]
  rw [mul_comm,Nat.mul_add_div (Nat.zero_lt_of_lt h),Nat.div_eq_of_lt h,add_zero]

private theorem step {a y t : ℕ} (h : y < t) : a*t+y+1 ≤ (a+1)*t := by
  rw [Nat.succ_mul]
  omega

private def part (p u r v s : ℕ) :=
  (((p*10+u)*shift r+r)*10+v)*shift s+s

variable (h : Case p r s q u v z w)
include h

private theorem part_bound (hu : u < 10) (hv : v < 10) :
    part p u r v s < 100*q*shift q*shift q := by
  have hp := h.pr.trans (h.rs.trans h.sq)
  have a : p*10+u+1 ≤ q*10 := by omega
  have b := (step (lt_shift r)).trans
    (Nat.mul_le_mul a (Nat.pow_le_pow_right (by decide : 0 < 10) (shift_mono (h.rs.trans h.sq).le)))
  have c := (step hv).trans (Nat.mul_le_mul_right 10 b)
  have d := (step (lt_shift s)).trans
    (Nat.mul_le_mul c (Nat.pow_le_pow_right (by decide : 0 < 10) (shift_mono h.sq.le)))
  exact d.trans (le_of_eq (by unfold shift;ring))

private theorem pair_false (hu : u < 10) (hv : v < 10) :
    firstPair (p^u*r^v*s^z) (((p*10+u)*shift r+r)*10+v) s z (shift r) = false := by
  simp only [firstPair,rawDiv,rawMod,Nat.mul_eq,Nat.pow_eq,
    (last hv).1,(last hv).2,(last (lt_shift r)).1,(last (lt_shift r)).2,
    (last hu).1,(last hu).2,candidate_true h.hp,candidate_true h.hr,candidate_true h.hs,
    Nat.beq_refl]
  rfl

private theorem decode_false (hq : q < 4473) (hu : u < 10) (hv : v < 10) (hz : z < 10) :
    decode (shift q) (p^u*r^v*s^z) (part p u r v s*10+z) = false := by
  have hsq := h.sq
  have hrs := h.rs
  have hs := h.ge.2.2.1
  have h1 : shift 1 = 10 := shift_digit (by decide) (by decide)
  have h2 : shift s*1 ≤ shift q := by
    rw [mul_one]
    exact Nat.pow_le_pow_right (by decide) (shift_mono hsq.le)
  have h3 : shift r*1 ≤ shift s := by
    rw [mul_one]
    exact Nat.pow_le_pow_right (by decide) (shift_mono hrs.le)
  have hd : s ∣ p^u*r^v*s^z := dvd_mul_of_dvd_right
    (dvd_pow (dvd_refl _) (Nat.ne_of_gt h.hz)) _
  simp only [decode,rawDiv,rawMod,(last hz).1,(last hz).2]
  change widths _ 1 _ 16 (shift 1) = false
  apply widths_false (show 1 ≤ s from h.hs.pos) (by omega) h2 _ (by decide)
  simp only [third,part,rawMod,rawDiv,(last (lt_shift s)).1,(last (lt_shift s)).2,
    Bool.cond_eq_ite,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,if_pos (And.intro hs
      (Nat.mod_eq_zero_of_dvd hd))]
  exact h1 ▸ widths_false (show 1 ≤ r from h.hr.pos) (by omega) h3
    (pair_false h hu hv) (by decide)

theorem exclude_high (hc : highJobs.accept = true) (hn : 10^15 ≤ p^u*r^v*s^z*q^w)
    (ho : HasOnce u v z w) (hw : 3 ≤ w) : False := by
  have hq := h.lower hn ho
  have hq' : q < 4473 := by
    by_contra! hbig
    have := (Nat.pow_le_pow_left hbig 2).trans (h.high hw).1
    omega
  obtain ⟨hu,hv,hz,hw',hb⟩ := h.single_digits hw hq
  have ht := high_at hc h.hq hq hq' hw'
  have he := h.eqn
  simp only [ThreeEnd.code,shift_digit h.hu hu,shift_digit h.hv hv,shift_digit h.hz hz,
    shift_digit (by omega : 0 < w) (by omega)] at he
  have hh := part_bound h hu hv
  have hf : 1 < q^w := lt_of_lt_of_le (by omega : 1 < q) (Nat.le_self_pow (by omega) q)
  simp only [power,Nat.pow_eq,Nat.mul_eq,Nat.add_eq,Bool.cond_eq_ite,Nat.ble_eq,if_pos hb] at ht
  apply Bool.false_ne_true
  rw [← decode_false h hq' hu hv hz]
  split at ht
  · rename_i hq₀
    have he' := h.third_once hn hw hq₀
    have htest := recover_at (M := p^u*r^v*s^z) ht hf hh (by
      rw [he,he',part]
      ring)
    rw [mul_comm 10,← he'] at htest
    exact htest
  have hh' : part p u r v s*10+z < 1000*q*shift q*shift q := by
    rw [show 1000*q*shift q*shift q=100*q*shift q*shift q*10 by ring]
    omega
  have htest := recover_at (M := p^u*r^v*s^z) ht hf hh' (by
    rw [he,part]
    ring)
  simpa only [one_mul,add_zero] using htest

end DecimalFixedPoint.Four
