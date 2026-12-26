import FourLift
import UniformRoot
import Mathlib.Data.Nat.Prime.Factorial

/-! # Why the two middle blocks are recovered by the search -/

namespace DecimalFixedPoint.Four
open DecimalFixedPoint.Uniform

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " %ₙ " => Nat.mod
local infixl:70 " /ₙ " => Nat.div

variable {p r s q F D C M A x b S y l i k m a : ℕ}

theorem candidate_true (hp : p.Prime) : candidate p = true := by
  simp only [candidate,Bool.cond_eq_ite,Nat.ble_eq]
  split
  · exact Tri.primeTest_iff.mpr ⟨hp,by omega⟩
  have hf : wheel ∣ Nat.factorial 503 := by
    apply Nat.dvd_of_mod_eq_zero
    decide +kernel
  apply Nat.beq_eq.mpr
  exact (hp.coprime_iff_not_dvd.mpr (fun hd => by
    have := hp.dvd_factorial.mp (dvd_trans hd hf)
    omega)).gcd_eq_one

private theorem sweep_step (test : ℕ → Bool) (k a : ℕ) :
    sweep test (k+1) a = (sweep test k a && sweep test k (a +ₙ Nat.pow 2 (k+1))) := rfl

private theorem sweep_at {test : ℕ → Bool} (h : sweep test k a = true)
    (hlo : a ≤ q) (hhi : q < a+2^(k+1)) (he : q%2 = a%2) : test q = true := by
  induction k generalizing a with
  | zero =>
    rw [show q=a by omega]
    exact h
  | succ k ih =>
    simp only [sweep_step,Bool.and_eq_true,Nat.add_eq,Nat.pow_eq] at h
    by_cases hc : q < a+2^(k+1)
    · exact ih h.1 hlo hc he
    rw [pow_succ] at hhi
    apply ih h.2 (by omega) (by omega)
    rw [pow_succ]
    omega

private theorem ranges_step (test : ℕ → Bool) (m i k a : ℕ) :
    ranges test m i (k+1) a =
      bif Nat.ble m a then Tri.Jobs.single true 1 else
        .pair (ranges test m i k a) (ranges test m i k (a +ₙ Nat.pow 2 (i+k+1))) := rfl

theorem ranges_at {test : ℕ → Bool} (h : (ranges test m i k a).accept = true)
    (hlo : a ≤ q) (hhi : q < a+2^(i+k+1)) (he : q%2 = a%2) (hq : q < m) :
    test q = true := by
  induction k generalizing a with
  | zero => exact sweep_at h hlo hhi he
  | succ k ih =>
    simp only [ranges_step,Bool.cond_eq_ite,Nat.ble_eq,if_neg (by omega : ¬m ≤ a),
      Tri.Jobs.accept,Bool.and_eq_true,Nat.add_eq,Nat.pow_eq] at h
    by_cases hc : q < a+2^(i+k+1)
    · exact ih h.1 hlo hc he
    rw [show i+(k+1)+1=i+k+1+1 by omega,pow_succ] at hhi
    apply ih h.2 (by omega) (by omega)
    rw [pow_succ]
    omega

private theorem lifts_step (b S M F D C hi k y : ℕ) :
    lifts b S M F D C hi (k+1) y =
      bif Nat.ble hi y then true else
      let r := (y -ₙ b) /ₙ (10 *ₙ S)
      let s := y %ₙ S
      ((!Nat.beq (M *ₙ F *ₙ r *ₙ s) (D *ₙ y +ₙ C)) || !candidate r || !candidate s) &&
        lifts b S M F D C hi k (y +ₙ F) := rfl

private theorem lifts_false {z hi : ℕ} (hr : r.Prime) (hs : s.Prime)
    (he : M*F*r*s = D*z+C) (hr' : (z-b)/(10*S) = r) (hs' : z%S = s)
    (hhi : z < hi) (hlo : y ≤ z) (hd : F ∣ z-y) : lifts b S M F D C hi k y = false := by
  induction k generalizing y with
  | zero =>
    change Nat.ble hi y = false
    exact Bool.eq_false_iff.mpr (fun h => (show ¬ hi ≤ y by omega) (Nat.ble_eq.mp h))
  | succ k ih =>
    simp only [lifts_step,Bool.cond_eq_ite,Nat.ble_eq,if_neg (by omega : ¬ hi ≤ y),
      Nat.mul_eq,Nat.sub_eq,Nat.add_eq,rawDiv,rawMod]
    rcases hlo.eq_or_lt with h | h
    · simp [h,hr',hs',candidate_true hr,candidate_true hs,he]
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hd
    have hv : F ∣ z-(y+F) := by
      rw [← Nat.sub_sub]
      exact Nat.dvd_sub hd (dvd_refl _)
    rw [ih (by omega) hv,Bool.and_false]

theorem first_offset {z : ℕ} (hl : l ≤ z) (hx : F ∣ x+z) :
    let start := l+(F-(x+l)%F)%F
    start ≤ z ∧ F ∣ z-start := by
  by_cases h : F = 0
  · subst F
    simp at hx
    simp [hx.1,hx.2,show l=0 by omega]
  have ha : x+l+(z-l) ≡ 0 [MOD F] := by
    rw [add_assoc,Nat.add_sub_of_le hl]
    exact Nat.modEq_zero_iff_dvd.mpr hx
  have hb := (Nat.mod_modEq (x+l) F).symm.add_right (F-(x+l)%F)
  rw [Nat.add_sub_of_le (Nat.mod_lt _ (by omega : 0 < F)).le] at hb
  have hc : (F-(x+l)%F)%F = (z-l)%F :=
    Nat.ModEq.add_left_cancel' _ ((hb.trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))).trans ha.symm)
  dsimp
  rw [hc]
  have := Nat.mod_add_div (z-l) F
  exact ⟨by omega,⟨(z-l)/F,by omega⟩⟩

theorem band_false {R : ℕ} (hr : r.Prime) (hs : s.Prime) (hrq : r < q)
    (hR : r < R) (hR' : R ≤ 10*r) (hS : s < S)
    (he : M*F*r*s = D*((10*A*R+1)*S+10*S*r+s)+C)
    (hx : F ∣ x+((10*A*R+1)*S+10*S*r+s)) :
    band M A q F D C x R S = false := by
  let b := (10*A*R+1)*S
  let z := b+10*S*r+s
  have h0 : 0 < S := by omega
  have hl : b+R*S ≤ z := by
    have hw := Nat.mul_le_mul_right S hR'
    rw [show 10*r*S=10*S*r by ring] at hw
    unfold z
    omega
  have ht := first_offset hl hx
  simp only [band,Bool.cond_eq_ite,Nat.ble_eq,Nat.mul_eq,Nat.add_eq,Nat.sub_eq,rawMod]
  apply lifts_false hr hs he _ _ _ ht.1 ht.2
  · rw [add_assoc,Nat.add_sub_cancel_left,
      Nat.mul_add_div (show 0 < 10*S by omega),Nat.div_eq_of_lt (by omega : s < 10*S),
      add_zero]
  · rw [show (10*A*R+1)*S+10*S*r+s = s + S*(10*A*R+1+10*r) by ring,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hS]
  · let v := if R ≤ q then R else q
    have hv : r+1 ≤ v := by unfold v;split <;> omega
    have hh := Nat.mul_le_mul_right S (Nat.mul_le_mul_left 10 hv)
    rw [show 10*(r+1)*S=10*S*r+10*S by ring] at hh
    unfold v at hh
    omega

def middle (A r s : ℕ) := (10*A*shift r+1)*shift s+10*shift s*r+s

theorem two_false (hr : r.Prime) (hs : s.Prime) (hrs : r < s) (hsq : s < q) (hq : q < 10^16)
    (he : M*F*r*s = D*middle A r s+C)
    (hx : F ∣ x+middle A r s) :
    two M A q (shift q) F D C x = false := by
  have hl : 1 ≤ r := hr.pos
  have hm (v : ℕ) (h : v ≤ q) : shift v*1 ≤ shift q := by
    rw [mul_one]
    exact Nat.pow_le_pow_right (by decide) (shift_mono h)
  change widths (shift q) 1 _ 16 (shift 1) = false
  apply widths_false hl (by omega) (hm r (by omega)) _ (by decide)
  apply widths_false hrs.le (by omega) (hm s hsq.le) _ hr.pos
  exact band_false hr hs (hrs.trans hsq) (lt_shift r) (shift_le hr.pos) (lt_shift s) he hx

theorem lift_mod {y j : ℕ} (hf : 1 < F) (hi : D*j%F = 1)
    (hd : F ∣ D*y+C) : F ∣ C*j%F+y := by
  have ht : D*j ≡ 1 [MOD F] := hi.trans (Nat.mod_eq_of_lt hf).symm
  have ha := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd j)
  rw [show (D*y+C)*j=C*j+D*j*y by ring] at ha
  apply Nat.modEq_zero_iff_dvd.mp
  have hb := ht.mul_right y
  rw [one_mul] at hb
  exact ((Nat.mod_modEq _ _).add hb.symm).trans ha

end DecimalFixedPoint.Four
