import AffineBlocks

/-! # A prime cannot be a repeated decimal block unless it is a repunit -/

namespace DecimalFixedPoint.Ones

open DecimalFixedPoint.Affine

variable {W f t q : ℕ}

private theorem multiple (W f t : ℕ) : W ∣ copies 0 W f t := by
  induction t with
  | zero => exact dvd_zero W
  | succ t ih => exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_refl W)

private theorem identity (t : ℕ) : 9*copies 0 1 1 t + 1 = 10^t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [copies,pow_succ 10 t,← ih]
    ring

theorem repeated (hq : q.Prime) (hf : 1 ≤ f) (ht : 2 ≤ t)
    (hw : 10^(f-1) ≤ W) (he : q=copies 0 W f t) :
    9*q+1=shift q := by
  have hW : 0 < W := (by positivity : 0 < 10^(f-1)).trans_le hw
  have hl : W < q := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [show 2+u=u+1+1 by omega,copies,copies] at he
    have : 0 < (copies 0 W f u * 10^f + W) * 10^f := by positivity
    omega
  have hw' : W=1 := (hq.eq_one_or_self_of_dvd W (he ▸ multiple W f t)).resolve_right hl.ne
  subst W
  have hf' : f=1 := by
    by_contra! h
    have ht' := Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ f-1 by omega)
    omega
  subst f
  have hi := identity t
  rw [← he] at hi
  have h₁ : 10^(t-1) ≤ q := by
    have h₀ := hq.pos
    rw [show 10^t=10^(t-1)*10 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]] at hi
    omega
  have hd := (Nat.lt_digits_length_iff (b:=10) (by decide) _).mpr h₁
  have hd' := (Nat.digits_length_le_iff (b:=10) (k:=t) (by decide) q).mpr (by omega)
  rw [hi,shift,show (Nat.digits 10 q).length=t by omega]

end DecimalFixedPoint.Ones
