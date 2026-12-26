import BalanceInteger

/-! # Bounding the common decimal place value by the description sizes -/

namespace DecimalFixedPoint.Balance

def limit (m A : ℕ) (l : List Block) : ℕ :=
  100*(A+1)*10^(l.length+1)*m*20^l.length*((l.length+1)*cost l)^2

variable {X m A : ℕ} {l : List Block} {L Δ : ℝ}

theorem Good.small (h : Good X l) (hm : 0 < m) (hs : limit m A l < X) :
    cost l < X ∧ radius X l ≤ 1/100 := by
  have hc := h.cost_pos
  have h₀ : 1 ≤ (A+1)*10^(l.length+1)*m*20^l.length :=
    Nat.succ_le_of_lt (by positivity)
  have hr : 0 < (l.length+1)*cost l := by positivity
  have h₁ : (l.length+1)*cost l ≤ ((l.length+1)*cost l)^2 :=
    Nat.le_self_pow (by decide) _
  have h₂ : 100*((l.length+1)*cost l) < X := by
    apply lt_of_le_of_lt _ hs
    have h₃ := Nat.mul_le_mul (Nat.mul_le_mul_left 100 h₀) h₁
    unfold limit
    simpa only [Nat.mul_one,← Nat.mul_assoc] using h₃
  have hx := Nat.zero_lt_of_lt h₂
  have ht : 1 ≤ tops l := h.tops_pos
  refine ⟨by nlinarith,?_⟩
  have hp : (0:ℝ) < tops l := by exact_mod_cast h.tops_pos
  unfold radius
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have h₃ := h₂.le.trans (Nat.le_mul_of_pos_left X ht)
  rw [one_mul,mul_comm _ (100:ℝ)]
  exact_mod_cast h₃

theorem Good.recover (h : Good X l) (hm : 0 < m)
    (hs : cost l < X) (hl : L ≤ (A:ℝ)+1)
    (h₀ : 0 < Δ) (h₁ : Δ ≤ 100*L*radius X l^2)
    (hi : Whole (10^(l.length+1)*m*tops l*bots l*X) Δ) :
    X ≤ limit m A l := by
  have hx := Nat.zero_lt_of_lt hs
  have ht := h.tops_pos
  have hb := h.bots_pos
  have ha : (1:ℝ) ≤ (10:ℝ)^(l.length+1)*m*tops l*bots l*X*Δ := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hi.one_le (by positivity) h₀
  have hr : (bots l:ℝ) ≤ 20^l.length*tops l := by exact_mod_cast h.ratio hs
  have h₂ : Δ ≤ 100*((A:ℝ)+1)*radius X l^2 := h₁.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by norm_num)) (sq_nonneg _))
  have hz : (X:ℝ) ≤ limit m A l := by
    calc
      _ ≤ (10:ℝ)^(l.length+1)*m*tops l*bots l*X*Δ*X := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right ha
          (show (0:ℝ) ≤ X by positivity)
      _ ≤ (10:ℝ)^(l.length+1)*m*tops l*(20^l.length*tops l)*X*
          (100*((A:ℝ)+1)*radius X l^2)*X := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul _ h₂ h₀.le (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr
          (by positivity)) (by positivity)
      _ = _ := by
        unfold radius limit
        push_cast
        field_simp
  exact_mod_cast hz

end DecimalFixedPoint.Balance
