import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # A local obstruction for three rational slopes -/

namespace DecimalFixedPoint.Cubic

variable {p : ℕ} [hp : Fact p.Prime] {a b c d r : ℚ}

private theorem no_root (hs : p = 2 ∨ p = 5) :
    ∀ x y : ZMod p, y ≠ 0 → y^2+x*y+x^2 ≠ 0 := by
  rcases hs with rfl|rfl <;> decide

theorem norm_sum_lt (ha : padicNorm p a < r) (hb : padicNorm p b < r) :
    padicNorm p (a+b) < r :=
  padicNorm.nonarchimedean.trans_lt (max_lt ha hb)

theorem norm_diff_le (ha : padicNorm p a ≤ r) (hb : padicNorm p b ≤ r) :
    padicNorm p (a-b) ≤ r :=
  padicNorm.sub.trans (max_le ha hb)

theorem norm_pos (ha : a ≠ 0) : 0 < padicNorm p a :=
  lt_of_le_of_ne (padicNorm.nonneg a) (padicNorm.nonzero ha).symm

theorem norm_den (ha : padicNorm p a ≤ 1) :
    padicNorm p (a.den:ℚ) = 1 := by
  apply (padicNorm.nat_eq_one_iff _).2
  intro hd
  have hn : ¬(p:ℤ) ∣ a.num := by
    rw [Int.natCast_dvd]
    intro hj
    exact hp.out.ne_one ((a.reduced.coprime_dvd_left hj).eq_one_of_dvd hd)
  have hm : 0 < padicNorm p (a.den:ℚ) := norm_pos (by exact_mod_cast a.den_nz)
  have hk : padicNorm p (a.num:ℚ) / padicNorm p (a.den:ℚ) ≤ 1 := by
    rw [← padicNorm.div,Rat.num_div_den]
    exact ha
  rw [(padicNorm.int_eq_one_iff a.num).2 hn,div_le_iff₀ hm,one_mul] at hk
  exact ((padicNorm.nat_lt_one_iff _).2 hd).not_ge hk

theorem norm_quad (hs : p = 2 ∨ p = 5) (ha : padicNorm p a ≤ 1) :
    padicNorm p (1+a+a^2) = 1 := by
  have hd := norm_den ha
  have ht : ¬(p:ℤ) ∣ (a.den:ℤ)^2+a.num*a.den+a.num^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact no_root hs _ _ (mt (ZMod.natCast_eq_zero_iff _ _).mp
      ((padicNorm.nat_eq_one_iff _).mp hd))
  have hu := (padicNorm.int_eq_one_iff _).mpr ht
  push_cast at hu
  have hx : (1+a+a^2)*(a.den*a.den) = (a.den:ℚ)^2+a.num*a.den+a.num^2 := by
    have hy : a*a.den = a.num :=
      (div_eq_iff (by exact_mod_cast a.den_nz : (a.den:ℚ) ≠ 0)).mp
        a.num_div_den |>.symm
    rw [← hy]
    ring
  rw [← hx,padicNorm.mul,padicNorm.mul,hd,one_mul,mul_one] at hu
  exact hu

private theorem largest (hs : p = 2 ∨ p = 5)
    (h : 0 < r) (ha : padicNorm p a = r) (hb : padicNorm p b ≤ r)
    (h₁ : padicNorm p (a+b+c) < r)
    (h₂ : padicNorm p (a*b+a*c+b*c) < r*r) : False := by
  have hn : a ≠ 0 := by
    intro hz
    rw [hz,padicNorm.zero] at ha
    exact h.ne ha
  have ht : padicNorm p (b/a) ≤ 1 := by
    rw [padicNorm.div,ha,div_le_iff₀ h,one_mul]
    exact hb
  have hu : padicNorm p ((a+b)*(a+b+c)) < r*r := by
    rw [padicNorm.mul]
    exact (mul_le_mul_of_nonneg_right
      (padicNorm.nonarchimedean.trans (max_le ha.le hb))
      (padicNorm.nonneg (p := p) _)).trans_lt (mul_lt_mul_of_pos_left h₁ h)
  have hv := padicNorm.sub.trans_lt (max_lt hu h₂)
  have hw : (a+b)*(a+b+c)-(a*b+a*c+b*c) = (a*a)*(1+b/a+(b/a)^2) := by
    field_simp
    ring
  rw [hw,padicNorm.mul,padicNorm.mul,norm_quad hs ht,ha,mul_one] at hv
  exact (lt_irrefl _ hv)

theorem slopes (hs : p = 2 ∨ p = 5) (h : 0 < r)
    (hr : max (padicNorm p a) (max (padicNorm p b) (padicNorm p c)) = r)
    (h₁ : padicNorm p (a+b+c) < r)
    (h₂ : padicNorm p (a*b+a*c+b*c) < r*r) : False := by
  obtain ⟨ha,hbc⟩ := max_le_iff.mp hr.le
  obtain ⟨hb,hc⟩ := max_le_iff.mp hbc
  rcases max_choice (padicNorm p a) (max (padicNorm p b) (padicNorm p c)) with hq|hq
  · exact largest hs h (hq.symm.trans hr) hb h₁ h₂
  rcases max_choice (padicNorm p b) (padicNorm p c) with ht|ht
  · rw [add_comm a b] at h₁
    rw [show a*b+a*c+b*c = b*a+b*c+a*c by ring] at h₂
    exact largest hs h (ht.symm.trans (hq.symm.trans hr)) ha h₁ h₂
  · rw [show a+b+c = c+a+b by ring] at h₁
    rw [show a*b+a*c+b*c = c*a+c*b+a*b by ring] at h₂
    exact largest hs h (ht.symm.trans (hq.symm.trans hr)) ha h₁ h₂

end DecimalFixedPoint.Cubic
