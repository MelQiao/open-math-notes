import SplitChoice

/-! # Effective height estimates from the other factor of the last two blocks -/

namespace DecimalFixedPoint.Affine

variable {M A L U i q P R : ℕ} {b : ℤ}

def lastValue (M A U i : ℕ) (b : ℤ) : ℤ :=
  10^i*(U:ℤ)^2-10*(10:ℤ)^i*(M+100:ℤ)*U*b+100*(M:ℤ)^2*A*b^2

theorem last_eval (M A U i : ℕ) (b : ℤ) :
    evalAt M A 1 i 0 (10^i*U) (-(M:ℤ)*b) =
      ((M:ℤ)*10^i)*lastValue M A U i b := by
  unfold evalAt lastValue
  push_cast
  rw [pow_succ (10:ℤ) i]
  ring

theorem last_abs (ha : 100*A+100 < M)
    (hu : U ≤ M*L) (hb : b.natAbs ≤ L) :
    (lastValue M A U i b).natAbs ≤ M*10^i*(M*L)^2 := by
  have ht : 1 ≤ 10^i := Nat.one_le_pow _ _ (by decide)
  have h₁ : ((M:ℤ)+100).natAbs ≤ 2*M := by omega
  unfold lastValue
  refine (Int.natAbs_add_le _ _).trans
    ((Nat.add_le_add (Int.natAbs_sub_le _ _) (Nat.le_refl _)).trans ?_)
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,
    show (10:ℤ).natAbs=10 from rfl,show (100:ℤ).natAbs=100 from rfl]
  calc
    _ ≤ 10^i*(M*L)^2+10*10^i*(2*M)*(M*L)*L+100*M^2*A*L^2 := by gcongr
    _ ≤ 10^i*(M*L)^2+10*10^i*(2*M)*(M*L)*L+10^i*(100*M^2*A*L^2) := by
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ ht) _
    _ = (1+20+100*A)*10^i*(M*L)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

theorem last_coprime (hg : Good M) (he : P+100*shift q=M*q)
    (hd : P ∣ M+10*shift q*(10*M*A*R+(M+100))) :
    P.Coprime (M*10^i) := by
  have hm : M.Coprime 10 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hg.1).symm.mul_right
      ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hg.2).symm
  have h₁ : M.Coprime (100*shift q) := (hm.pow_right 2).mul_right (hm.pow_right _)
  have h₂ : P.Coprime M := by
    apply Nat.coprime_of_dvd'
    intro p _ hx hy
    have h₃ : p ∣ 100*shift q := (Nat.dvd_add_iff_right hx).mpr
      (he.symm ▸ (dvd_mul_of_dvd_left hy q))
    exact h₁ ▸ Nat.dvd_gcd hy h₃
  apply h₂.mul_right
  apply Nat.Coprime.pow_right
  apply Nat.coprime_of_dvd'
  intro p _ hx hy
  have h₃ : p ∣ M := (Nat.dvd_add_iff_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hy _) _)).mpr (dvd_trans hx hd)
  exact h₂ ▸ Nat.dvd_gcd hx h₃

end DecimalFixedPoint.Affine
