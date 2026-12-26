import SharedLift

/-! # The identity at the zero place value cannot hold -/

namespace DecimalFixedPoint.Shared

variable {l r A B C : ℤ} {j : ℕ}

private theorem small_ratio (hr : 900*r^2 ≤ l^2) (hj : 1 ≤ j) :
    900*(r^j)^2 ≤ (l^j)^2 := by
  have hs : r^2 ≤ l^2 := by linarith [sq_nonneg r]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  calc
    _ = 900*r^2*(r^2)^k := by ring
    _ ≤ l^2*(l^2)^k := by gcongr
    _ = _ := by ring

private theorem gap_impossible (hC : 0 < C) (hl : l ≠ 0) (hr : 900*r^2 ≤ l^2)
    (hA : 100*A^2 ≤ C) (hB : 100*B^2 ≤ l^2*C)
    (he : (2*B-(l+r)*A)^2=(r-l)^2*C) : False := by
  have ht : (l+r)^2 ≤ 4*l^2 := by linarith [sq_nonneg (l-r),sq_nonneg r]
  have hs : 4*(r-l)^2 ≥ l^2 := by linarith [sq_nonneg (l-2*r),sq_nonneg r]
  have hu : (2*B-(l+r)*A)^2 ≤ 8*B^2+2*(l+r)^2*A^2 := by
    linarith only [sq_nonneg (2*B+(l+r)*A)]
  have hv : (l+r)^2*(100*A^2) ≤ 4*l^2*C := by gcongr
  linarith only [hB,he,hu,hv,mul_le_mul_of_nonneg_right hs hC.le,
    show 0 < l^2*C by positivity]

variable {L R Q W : ℤ} {t : State}

private theorem form_scaled (hR : -R = l*r) (hr : 900*r^2 ≤ l^2)
    (hC : 0 < C) (h₀ : 100*(t.form Q)^2 ≤ C)
    (h₁ : ((walk L R t 1).form Q)^2 ≤ 9*l^2*C) (hj : 2 ≤ j) :
    100*((walk L R t j).form Q)^2 ≤ (l^j)^2*C := by
  have hu : ∀ i : ℕ, ((walk L R t i).form Q)^2 ≤ 9*(l^i)^2*C := by
    intro i
    induction i using Nat.twoStepInduction with
    | zero =>
      rw [walk,pow_zero]
      linarith only [hC,h₀]
    | one => simpa using h₁
    | more i ih _ =>
      have hs : r^2 ≤ l^2 := by linarith [sq_nonneg r]
      rw [form_pair,hR,mul_pow,mul_pow]
      calc
        _ ≤ l^2*l^2*(9*(l^i)^2*C) := by gcongr
        _ = _ := by ring
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm 2,form_pair,hR,mul_pow,mul_pow]
  calc
    _ ≤ 100*(l^2*r^2*(9*(l^i)^2*C)) := by gcongr; exact hu i
    _ = (900*r^2)*(l^2*(l^i)^2*C) := by ring
    _ ≤ l^2*(l^2*(l^i)^2*C) := by gcongr
    _ = _ := by ring

/-- The growing direction dominates the other direction by a factor
of at least thirty at the specialization L = Q. -/
theorem positive_obstruction {c : ℤ} (hW : Q^2+R=W^2)
    (hC : 0 < W^2*c) (hl : Q+W ≠ 0) (hr : 900*(Q-W)^2 ≤ (Q+W)^2)
    (h₀ : 100*(t.form Q)^2 ≤ W^2*c)
    (h₁ : (Q*t.form Q-W^2*t.a)^2 ≤ 9*(Q+W)^2*(W^2*c)) (hj : 2 ≤ j)
    (he : (2*(walk L R t j).form Q-((Q+W)^j+(Q-W)^j)*t.form Q)^2 =
      ((Q-W)^j-(Q+W)^j)^2*W^2*c) : False := by
  rw [mul_assoc _ (W^2) c] at he
  apply gap_impossible hC (pow_ne_zero j hl) (small_ratio hr (by omega)) h₀ _ he
  refine form_scaled (by linarith only [hW]) hr hC h₀ ?_ hj
  rwa [form_one hW]

theorem negative_obstruction {c : ℤ} (hc : c < 0) (hW : W < 0)
    (hr : Q-W < 0) (hj : 2 ≤ j)
    (he : (2*(walk L R t j).form Q-((Q+W)^j+(Q-W)^j)*t.form Q)^2 =
      ((Q-W)^j-(Q+W)^j)^2*W^2*c) : False := by
  have hu : (Q-W)^j-(Q+W)^j ≠ 0 := by
    intro h
    have ha := congrArg (fun x : ℤ => |x|) (sub_eq_zero.mp h)
    rw [abs_pow,abs_pow,abs_of_neg hr,abs_of_neg (show Q+W<0 by omega)] at ha
    exact (pow_lt_pow_left₀ (by omega : -(Q-W) < -(Q+W)) (by omega) (by omega : j ≠ 0)).ne ha
  have hh : 0 < ((Q-W)^j-(Q+W)^j)^2*W^2 :=
    mul_pos (sq_pos_of_ne_zero hu) (sq_pos_of_ne_zero hW.ne)
  exact (mul_neg_of_pos_of_neg hh hc).not_ge (he ▸ sq_nonneg _)

end DecimalFixedPoint.Shared
