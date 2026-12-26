import SharedInput

/-! # Heights of the six coefficients and the two directions -/

namespace DecimalFixedPoint.Shared

variable {X δ u v w g f h : ℤ}

theorem coefficient_size (hX : 8 ≤ X) (hδ : |δ| ≤ X^2)
    (hu : |u| ≤ X^2) (hv : |v| ≤ X^2) (hw : |w| ≤ X^2)
    (hg : |g| ≤ X^2) (hf : |f| ≤ X^2) (hh : |h| ≤ X^2) :
    let P := u^2
    let Q := u*v+2*δ*g
    let R := -4*δ*g*(u*v+δ*g)
    let W := u*v
    let J := u^2*(2*u*w+4*δ*f)
    let K := 2*u^2*v*w
    let E := u^2*(w^2+4*δ*h)
    P ≤ X^9 ∧ |Q| ≤ X^9 ∧ |R| ≤ X^9 ∧ |J| ≤ X^9 ∧ |K| ≤ X^9 ∧ |E| ≤ X^9 ∧
    |W| ≤ X^9 ∧ |Q+W| ≤ X^9 ∧ |Q-W| ≤ X^9 ∧ Q^2+R=W^2 := by
  have hp : 0 < X := by omega
  have hs : 8*X^8 ≤ X^9 := by rw [pow_succ' X 8];gcongr
  have ht : X^4 ≤ X^8 := pow_le_pow_right₀ (by omega) (by decide)
  have h₀ : |u^2| ≤ X^4 := by
    rw [abs_pow,show X^4=(X^2)^2 by ring]
    gcongr
  have h₁ : |u*v| ≤ X^4 := by
    rw [abs_mul,show X^4=X^2*X^2 by ring]
    gcongr
  have h₂ : |δ*g| ≤ X^4 := by
    rw [abs_mul,show X^4=X^2*X^2 by ring]
    gcongr
  have h₃ : |u*v+δ*g| ≤ 2*X^4 := by linarith only [abs_add_le (u*v) (δ*g),h₁,h₂]
  have h₄ : |u*v+2*δ*g| ≤ 3*X^4 := by
    refine (abs_add_le _ _).trans ?_
    rw [mul_assoc 2,abs_mul 2,abs_of_pos (by decide : (0:ℤ)<2)]
    linarith only [h₁,h₂]
  have h₅ : |2*u*w+4*δ*f| ≤ 6*X^4 := by
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_of_pos (by decide : (0:ℤ)<2),abs_of_pos (by decide : (0:ℤ)<4)]
    calc
      _ ≤ 2*X^2*X^2+4*X^2*X^2 := by gcongr
      _ = _ := by ring
  have h₆ : |w^2+4*δ*h| ≤ 5*X^4 := by
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_pow,abs_of_pos (by decide : (0:ℤ)<4)]
    calc
      _ ≤ (X^2)^2+4*X^2*X^2 := by gcongr
      _ = _ := by ring
  have ha : 0 ≤ X^8 := by positivity
  refine ⟨(le_abs_self _).trans (h₀.trans (by omega)),h₄.trans (by omega),
    ?_,?_,?_,?_,h₁.trans (by omega),?_,?_,?_⟩
  · rw [mul_assoc (-4),abs_mul,abs_mul (-4),abs_of_neg (show (-4:ℤ)<0 by decide)]
    calc
      _ ≤ -(-4)*X^4*(2*X^4) := by gcongr
      _ = 8*X^8 := by ring
      _ ≤ _ := hs
  · rw [abs_mul]
    calc
      _ ≤ X^4*(6*X^4) := by gcongr
      _ = 6*X^8 := by ring
      _ ≤ _ := by omega
  · simp only [abs_mul,abs_of_pos (by decide : (0:ℤ)<2)]
    calc
      _ ≤ 2*X^4*X^2*X^2 := by gcongr
      _ = 2*X^8 := by ring
      _ ≤ _ := by omega
  · rw [abs_mul]
    calc
      _ ≤ X^4*(5*X^4) := by gcongr
      _ = 5*X^8 := by ring
      _ ≤ _ := by omega
  · exact (abs_add_le _ _).trans (by omega)
  · exact (abs_sub _ _).trans (by omega)
  · ring

end DecimalFixedPoint.Shared
