import SharedWalk
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-! # Size estimates that lift the modular identity to the integers -/

namespace DecimalFixedPoint.Shared

variable {L R H Q W m c : ℤ} {t : State} {j : ℕ}

theorem walk_height (hH : 1 ≤ H) (hR : |R| ≤ H)
    (ha : |t.a| ≤ 2*H^2) (hb : |t.b| ≤ 2*H^2) (L : ℤ) (i : ℕ) :
    |(walk L R t i).a| ≤ 2*H^(i+2) ∧ |(walk L R t i).b| ≤ 2*H^(i+2) := by
  have hp : 0 < H := by omega
  induction i with
  | zero => exact ⟨ha,hb⟩
  | succ i ih =>
    rw [walk]
    dsimp only
    refine ⟨ih.2.trans ?_, ?_⟩
    · gcongr
      omega
    · rw [abs_mul,abs_neg]
      calc
        _ ≤ H*(2*H^(i+2)) := by gcongr; exact ih.1
        _ = _ := by ring

private theorem form_height (hH : 1 ≤ H) (hR : |R| ≤ H)
    (ha : |t.a| ≤ 2*H^2) (hb : |t.b| ≤ 2*H^2) (hQ : |Q| ≤ H) (L : ℤ) (j : ℕ) :
    |(walk L R t j).form Q| ≤ 4*H^(j+3) := by
  have hp : 0 < H := by omega
  obtain ⟨h₁,h₂⟩ := walk_height hH hR ha hb L j
  unfold State.form
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  calc
    _ ≤ 2*H^(j+2)*H+2*H^(j+3) := by
      refine add_le_add (by gcongr) (h₂.trans ?_)
      gcongr
      omega
    _ = _ := by ring

private theorem gap_size {l r A B : ℤ} (hH : 116 ≤ H) (hj : 2 ≤ j)
    (hl : |l| ≤ H) (hr : |r| ≤ H) (hA : |A| ≤ H^2)
    (hB : |B| ≤ 4*H^(j+3)) (hW : |W| ≤ H) (hc : |c| ≤ 4*H^3) :
    |(r^j-l^j)^2*W^2*c-(2*B-(l^j+r^j)*A)^2| ≤ H^(8*j-1) := by
  have hp : 0 < H := by omega
  have hone : 1 ≤ H := by omega
  have h₁ : |l^j| ≤ H^j := by rw [abs_pow]; gcongr
  have h₂ : |r^j| ≤ H^j := by rw [abs_pow]; gcongr
  have h₃ : |r^j-l^j| ≤ 2*H^j := by linarith only [h₁,h₂,abs_sub (r^j) (l^j)]
  have h₄ : |l^j+r^j| ≤ 2*H^j := by linarith only [h₁,h₂,abs_add_le (l^j) (r^j)]
  have h₅ : |2*B-(l^j+r^j)*A| ≤ 10*H^(j+3) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos (show (0:ℤ)<2 by decide),abs_mul]
    calc
      _ ≤ 2*(4*H^(j+3))+(2*H^j)*H^3 := by
        refine add_le_add (by gcongr) (mul_le_mul h₄ (hA.trans ?_) (abs_nonneg _) (by positivity))
        exact pow_le_pow_right₀ hone (by decide)
      _ = _ := by ring
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_pow]
  calc
    _ ≤ (2*H^j)^2*H^2*(4*H^3)+(10*H^(j+3))^2 := by gcongr
    _ = 16*H^(2*j+5)+100*H^(2*j+6) := by ring
    _ ≤ 16*H^(2*j+6)+100*H^(2*j+6) := by gcongr;omega
    _ = 116*H^(2*j+6) := by ring
    _ ≤ H*H^(2*j+6) := by gcongr
    _ = H^(2*j+7) := by ring
    _ ≤ _ := pow_le_pow_right₀ hone (by omega)

/-- When the smaller place value exceeds the coefficient bound, the two
sides forced by a zero of the recurrence are exactly equal. -/
theorem vanish_exact (hH : 116 ≤ H) (hj : 2 ≤ j) (hm : H^(8*j-1) < m)
    (hR : |R| ≤ H) (hQ : |Q| ≤ H) (hw : |W| ≤ H)
    (hl : |Q+W| ≤ H) (hr : |Q-W| ≤ H)
    (ha : |t.a| ≤ 2*H^2) (hb : |t.b| ≤ 2*H^2)
    (hA : |t.form Q| ≤ H^2) (hc : |c| ≤ 4*H^3)
    (hL : L ≡ Q [ZMOD m]) (hW : Q^2+R=W^2)
    (hx : t.x ≡ 0 [ZMOD m]) (hy : t.y^2 ≡ c [ZMOD m])
    (hz : (walk L R t j).x = 0) :
    (2*(walk L R t j).form Q-((Q+W)^j+(Q-W)^j)*t.form Q)^2 =
    ((Q-W)^j-(Q+W)^j)^2*W^2*c := by
  have hd := Int.modEq_iff_dvd.mp (vanish_mod hL hW hx hy hz)
  have he := (gap_size hH hj hl hr hA
    (form_height (by omega) hR ha hb hQ L j) hw hc).trans_lt hm
  apply Eq.symm
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [Int.abs_eq_natAbs] at he
  omega

end DecimalFixedPoint.Shared
