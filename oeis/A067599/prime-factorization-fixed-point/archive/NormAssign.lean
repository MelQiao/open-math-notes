import NormRoot
import LastHeight

/-! # The denominator determines which root is divisible by a given prime -/

namespace DecimalFixedPoint.NormWheel

open DecimalFixedPoint.Affine

variable {M A U i u v a c x y : ℕ} {w b : ℤ}

private theorem product_zero (he : evalAt M A 1 i 0 u w=0)
    (hs : x+y=10^(i%2)*10^(i/2)*(M+100)) (hp : x*y=10^(i%2)*M^2*A) :
    ((M:ℤ)*u+10*10^(i/2)*w*x)*((M:ℤ)*u+10*10^(i/2)*w*y)=0 := by
  unfold evalAt at he
  simp only [pow_zero,one_mul,pow_one,show 1+1=2 by rfl] at he
  rw [pow_succ' (10:ℤ) i, show (10:ℤ)^i=10^(i%2)*(10^(i/2))^2 by
    rw [← pow_mul,← pow_add,show i%2+i/2*2=i by omega]] at he
  zify at hs hp
  linear_combination (M:ℤ)*he +
    10*(M:ℤ)*u*10^(i/2)*w*hs + 100*(10^(i/2))^2*w^2*hp

theorem assigned (hm : 0<M) (ha : 0<A) (hu : 0<u) (he : evalAt M A 1 i 0 u w=0) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x+y=10^(i%2)*10^(i/2)*(M+100) ∧
      x*y=10^(i%2)*M^2*A ∧ (M:ℤ)*u+10*10^(i/2)*w*x=0 := by
  obtain ⟨x,y,hx,hy,hs,hp⟩ := split_scale hm ha hu he
  rcases mul_eq_zero.mp (product_zero he hs hp) with h|h
  · exact ⟨x,y,hx,hy,hs,hp,h⟩
  rw [add_comm x] at hs
  rw [mul_comm x] at hp
  exact ⟨y,x,hy,hx,hs,hp,h⟩

theorem assign_last (hg : Good M) (hc : M.Coprime c) (hm : 0<M)
    (hU : U+100*c=M*a)
    (hx : (M:ℤ)*↑(10^i*U:ℕ)+10*10^(i/2)*(-(M:ℤ)*b)*x=0)
    (hp : x*y=10^(i%2)*M^2*A) : M^2 ∣ y := by
  have hu : M.Coprime U := by
    have h₀ : M.Coprime (100*c) := (hg.unit_ten.pow_right 2).mul_right hc
    apply Nat.coprime_of_dvd'
    intro r _ h₁ h₂
    have h₃ : r ∣ U+100*c := hU.symm ▸ dvd_mul_of_dvd_left h₁ a
    exact h₀ ▸ Nat.dvd_gcd h₁ ((Nat.dvd_add_iff_right h₂).mpr h₃)
  have hd : x ∣ 10^i*U := by
    rw [← Int.natCast_dvd_natCast]
    refine ⟨10*10^(i/2)*b,?_⟩
    apply mul_left_cancel₀ (show (M:ℤ) ≠ 0 by omega)
    linear_combination hx
  have hco := ((hg.unit_ten.pow_right i).mul_right hu).of_dvd_right hd
  apply (hco.pow_left 2).dvd_of_dvd_mul_left
  rw [hp]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem assign_before (hg : Good M) (hc : M.Coprime c)
    (hx : (M:ℤ)*↑(M*a:ℕ)+10*10^(i/2)*(10*(c:ℤ)-M*b)*x=0) :
    M^2 ∣ x := by
  have hv : M.Coprime (10*(c:ℤ)-M*b).natAbs := by
    apply Nat.coprime_of_dvd'
    intro r _ h₁ h₂
    have h₃ : (r:ℤ) ∣ 10*(c:ℤ)-M*b := Int.natAbs_dvd_natAbs.mp (by simpa using h₂)
    have h₄ : r ∣ 10*c := by
      rw [← Int.natCast_dvd_natCast]
      push_cast
      exact (dvd_sub_left (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr h₁) _)).mp h₃
    exact (hg.unit_ten.mul_right hc) ▸ Nat.dvd_gcd h₁ h₄
  have hd : (M:ℤ)^2 ∣ 10*10^(i/2)*(10*(c:ℤ)-M*b)*x := by
    refine ⟨-(a:ℤ),?_⟩
    push_cast at hx
    linear_combination hx
  have he := Int.natAbs_dvd_natAbs.mpr hd
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,
    show (10:ℤ).natAbs=10 from rfl] at he
  exact (((hg.unit_ten.mul_right (hg.unit_ten.pow_right _)).mul_right hv).pow_left 2
    ).dvd_of_dvd_mul_left he

end DecimalFixedPoint.NormWheel
