import ClearDecode
import LowWord
import PeriodLift

/-! # A long central repetition determines the cofactor and the entire suffix -/

namespace DecimalFixedPoint.Clear

open OeisA67599 Progression DecimalFixedPoint.Affine

variable {n m q f t P W S l H b X : ℕ}

private theorem common (hf : 0 < f) (hb : b = 10^f-1) (hx : W*10^l ≤ b*S) :
    Nat.gcd b (b*S-W*10^l) = Nat.gcd b W := by
  have hc : b.Coprime 10 := by
    rw [hb]
    apply Nat.coprime_of_dvd'
    intro d _ hx hy
    have hd := hy.trans (Nat.pow_dvd_pow 10 (show 1 ≤ f from hf))
    exact (Nat.dvd_add_right hx).mp (by
      rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
      exact hd)
  rw [← (hc.symm.pow_left l).gcd_mul_right_cancel_right W]
  have he := Nat.sub_add_cancel hx
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    apply (Nat.dvd_add_iff_right (Nat.gcd_dvd_right _ _)).mpr
    rw [he]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    apply (Nat.dvd_add_iff_left (Nat.gcd_dvd_right _ _)).mpr
    rw [he]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _

private theorem continuation {v : ℕ} (hm : 10 < m-10) (hb : 0 < b)
    (h : b = (m-10)*v) (he : b*S-X = m*v) (hx : b+X < b*S) :
    S = X/b+2 := by
  have hv : 0 < v := Nat.pos_of_dvd_of_pos (by rw [h];exact dvd_mul_left _ _) hb
  have h₁ := Nat.mul_lt_mul_of_pos_right hm hv
  have h₂ : m*v = b+10*v := by rw [h,←add_mul,Nat.sub_add_cancel (by omega)]
  have h₃ := Nat.mod_add_div X b
  have h₄ := Nat.mod_lt X hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl|hl
  · have hu := Nat.mul_le_mul_left b (show S ≤ X/b+1 by omega)
    rw [Nat.mul_succ] at hu
    omega
  · have hu := Nat.mul_le_mul_left b (show X/b+3 ≤ S by omega)
    rw [mul_add] at hu
    omega

theorem word (hn : 2 ≤ n) (ha : a n = n) (hf : 0 < f)
    (hp : P < 10^H) (hw : W < 10^f) (hpw : 0 < P+W)
    (hl : l ≤ H) (hs : S < 10^l) (he : n = copies P W f t*10^l+S)
    (hd : threshold (few n 2) (f+H) ≤ f*t+l) :
    let b := 10^f-1
    S = W*10^l/b+2 ∧
    ∃ m q, n = m*q ∧ 2 ≤ m ∧ Nat.Prime q ∧ (∀ p ∈ m.primeFactors, p < q) ∧
      b = (m-10)*Nat.gcd b W ∧ period m ∣ f ∧
      b*S = W*10^l + m*Nat.gcd b W := by
  let b := 10^f-1
  have hf' : 10 ≤ 10^f := Nat.pow_le_pow_right (by decide : 0 < 10) hf
  have hb : 0 < b := by unfold b;omega
  have hb' : b < 10^f := by unfold b;omega
  have h₀ : P*b+W < 10^(f+H) := by
    have h₁ := Nat.mul_le_mul_right b (show P+1 ≤ 10^H from hp)
    have h₂ := Nat.mul_lt_mul_of_pos_right hb' (by positivity : 0 < 10^H)
    rw [add_mul,one_mul,mul_comm (10^H)] at h₁
    have hw' : W ≤ b := by unfold b;omega
    rw [pow_add]
    omega
  have h₁ : 0 < P*b+W := by
    have := Nat.le_mul_of_pos_right P hb
    omega
  have hl' := Nat.pow_le_pow_right (by decide : 0 < 10) hl
  have h₂ : W*10^l < 10^(f+H) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le hw hl' (by positivity)
  have h₃ : b*S < 10^(f+H) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le hb' (hs.le.trans hl') (by positivity)
  have hh := LowLast.decimal (f:=f) P W t l S
  rw [←he] at hh
  obtain ⟨hx,m,q,rfl,hm,hq,hmax,h₄,h₅⟩ :=
    decode hn ha (by omega : 1 ≤ f+H) hb
      (hb'.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
      h₁ h₀ h₂ h₃ hh hd
  have hu := common hf (rfl : b = 10^f-1) (show W*10^l ≤ b*S by omega)
  rw [hu] at h₄ h₅
  obtain ⟨hl₀,hu₀⟩ := prefix_range hq ((last_prime_iff hm hq hmax).mp ha)
  exact ⟨continuation (by omega) hb h₄ h₅ hx,m,q,rfl,hm,hq,hmax,h₄,
    order_iff.mpr ⟨_,h₄⟩,by
      change b*S = W*10^l + m*Nat.gcd b W
      rw [←h₅,Nat.add_sub_of_le (by omega)]⟩

end DecimalFixedPoint.Clear

