import LocalSplit

/-! # The quadratic case, including odd differences of decimal lengths -/

namespace DecimalFixedPoint.Affine

variable {A M u i Y z : ℕ} {v : ℤ}

private theorem scaled_monic (hm : 0 < M) (ha : 0 < A) (hu : 0 < u)
    (hz : 0 < z) (hy : 0 < Y)
    (he : (M:ℤ)*u^2 + 10*(z:ℤ)*Y^2*v*(10*M*A*v+((M:ℤ)+100)*u)=0) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x+y=z*Y*(M+100) ∧ x*y=z*M^2*A := by
  have hv : v < 0 := by
    by_contra! h
    exact (ne_of_gt (by positivity)) he
  have hp := Int.natAbs_pos.mpr hv.ne
  apply split_monic hu (show 0 < 10*z*Y*M*A*v.natAbs by positivity) (by positivity)
  rw [show v=-(v.natAbs:ℤ) by omega] at he
  zify
  push_cast at he
  linear_combination (z:ℤ)*M*A*he

theorem split_scale (hm : 0 < M) (ha : 0 < A) (hu : 0 < u)
    (he : evalAt M A 1 i 0 u v=0) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧
      x+y=10^(i%2)*10^(i/2)*(M+100) ∧ x*y=10^(i%2)*M^2*A := by
  apply scaled_monic (v:=v) hm ha hu (by positivity) (by positivity)
  unfold evalAt at he
  simp only [pow_zero,one_mul,pow_one,show 1+1=2 by rfl] at he
  push_cast
  rw [← pow_mul,show i/2*2=i-i%2 by omega]
  rw [pow_succ' (10:ℤ) i,show (10:ℤ)^i=10^(i%2)*10^(i-i%2) from by
    rw [← pow_add,show i%2+(i-i%2)=i by omega]] at he
  linear_combination he

theorem split_interval (hm : 0 < M) (ha : 0 < A) (hu : 0 < u)
    (he : evalAt M A 1 i 0 u v=0) :
    4*M^2*A ≤ 10^i*(M+100)^2 ∧ 10^(i/2)*(M+100) ≤ M^2*A+1 := by
  obtain ⟨x,y,hx,hy,hs,hp⟩ := split_scale hm ha hu he
  have hz : 0 < 10^(i%2) := by positivity
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hz
    have hb : 4*(x*y) ≤ (x+y)^2 := by nlinarith [sq_nonneg ((x:ℤ)-y)]
    rw [hp,hs] at hb
    conv_rhs => arg 2;arg 1;arg 2;rw [show i=i%2+i/2*2 by omega]
    rw [pow_add,pow_mul]
    linear_combination hb
  · apply Nat.le_of_mul_le_mul_left _ hz
    have hb : x+y ≤ x*y+1 := by nlinarith
    rw [hs,hp] at hb
    rw [← mul_assoc,mul_add _ _ 1,mul_one,← mul_assoc (10^(i%2)) (M^2) A]
    omega

end DecimalFixedPoint.Affine
