import SharedPlace

/-! # The two specialized initial values for a common quotient -/

namespace DecimalFixedPoint.Shared

variable {u v w f h δ k B : ℤ}

/-- The two small ratios in the positive-discriminant case. -/
private theorem ratios (hd : 0 < δ) (hk : 0 < k) (hf : 0 < f)
    (hw : w = 10*δ) (hh : 2500*δ ≤ h) (hs : 100*k*δ+f ≤ 2*h)
    (ht : δ*h ≤ 9*B^2) :
    100*w^2 ≤ w^2+4*δ*h ∧
    δ^2*(100*k*δ+f)^2 ≤ 9*B^2*(w^2+4*δ*h) := by
  have hp : 0 < h := by omega
  constructor
  · rw [hw]
    linarith only [mul_le_mul_of_nonneg_left hh hd.le,sq_nonneg δ]
  · calc
      _ ≤ δ^2*(2*h)^2 := by gcongr
      _ = δ*h*(4*δ*h) := by ring
      _ ≤ 9*B^2*(w^2+4*δ*h) := by
        exact mul_le_mul ht (le_add_of_nonneg_left (sq_nonneg w)) (by positivity) (by positivity)

private theorem identity (hu : u=B+10*k*δ) (hw : w=10*δ) (v f : ℤ) :
    v*(B-10*k*δ)*(2*u^4*v*w)-(u*v)^2*(u^2*(2*u*w+4*δ*f)) =
    -4*u^4*v^2*δ*(100*k*δ+f) := by
  calc
    _ = -4*u^4*v^2*δ*(10*k*w+f) := by
      linear_combination -2*u^4*v^2*w*hu
    _ = _ := by rw [hw]; ring

private theorem specialize_positive (hu : u=B+10*k*δ) (hw : w=10*δ)
    (hv : v < 0) (hk : 0 < k) (hd : 0 < δ) (hf : 0 < f)
    (he : 30*(10*k*δ) ≤ B) (hh : 2500*δ ≤ h) (hs : 100*k*δ+f ≤ 2*h)
    (ht : δ*h ≤ 9*B^2) :
    Obstruction (v*(B-10*k*δ)) (u*v) (u^2*(2*u*w+4*δ*f))
      (2*u^4*v*w) (4*u^6*(w^2+4*δ*h)) := by
  have hB : 0 < B := lt_of_lt_of_le (by positivity) he
  have pu : 0 < u := by rw [hu];positivity
  have pv : v ≠ 0 := hv.ne
  have ph : 0 < h := by omega
  have hl : v*(B-10*k*δ)+u*v = 2*v*B := by rw [hu];ring
  have hr : v*(B-10*k*δ)-u*v = -2*v*(10*k*δ) := by rw [hu];ring
  have hc : (u*v)^2*(4*u^6*(w^2+4*δ*h))=4*u^8*v^2*(w^2+4*δ*h) := by ring
  obtain ⟨h₁,h₂⟩ := ratios hd hk hf hw hh hs ht
  right
  rw [hl,hr,hc,identity hu hw]
  refine ⟨by positivity,by positivity,?_,?_,?_⟩
  · calc
      _ = 4*v^2*(30*(10*k*δ))^2 := by ring
      _ ≤ 4*v^2*B^2 := by gcongr
      _ = _ := by ring
  · calc
      _ = 4*u^8*v^2*(100*w^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  · calc
      _ = 16*u^8*v^4*(δ^2*(100*k*δ+f)^2) := by ring
      _ ≤ 16*u^8*v^4*(9*B^2*(w^2+4*δ*h)) :=
        mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = _ := by ring

/-- Algebraic obstruction before expanding the parameters M,N,A,C. -/
theorem specialize (hu : u=B+10*k*δ) (hw : w=10*δ)
    (pu : 0 < u) (hv : v < 0) (hk : 0 < k) (hd : δ ≠ 0)
    (hf : 0 < f) (hg : 0 < 25*δ+h)
    (hp : 0 < δ → 30*(10*k*δ) ≤ B ∧ 2500*δ ≤ h ∧ 100*k*δ+f ≤ 2*h ∧ δ*h ≤ 9*B^2) :
    Obstruction (u*v+2*δ*(-10*k*v)) (u*v) (u^2*(2*u*w+4*δ*f))
      (u^2*(2*u^2*v*w)) (4*(u^2)^2*(u^2*(w^2+4*δ*h))) := by
  rw [show u*v+2*δ*(-10*k*v)=v*(B-10*k*δ) by rw [hu];ring,
    show u^2*(2*u^2*v*w)=2*u^4*v*w by ring,
    show 4*(u^2)^2*(u^2*(w^2+4*δ*h))=4*u^6*(w^2+4*δ*h) by ring]
  rcases lt_or_gt_of_ne hd with hn|hn
  · left
    refine ⟨?_,mul_neg_of_pos_of_neg pu hv,?_⟩
    · rw [hw,show (10*δ)^2+4*δ*h=4*δ*(25*δ+h) by ring]
      exact mul_neg_of_pos_of_neg (by positivity)
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by decide) hn) hg)
    · rw [hu,show v*(B-10*k*δ)-(B+10*k*δ)*v=20*k*(-v)*δ by ring]
      have : 0 < -v := by omega
      exact mul_neg_of_pos_of_neg (by positivity) hn
  · obtain ⟨he,hh,hs,ht⟩ := hp hn
    exact specialize_positive hu hw hv hk hn hf he hh hs ht

end DecimalFixedPoint.Shared
