import SplitDistance

/-! # A test depending only on the length gap and the size of the prefix -/

namespace DecimalFixedPoint.Affine

open OeisA67599

variable {M T c r q i d N X : ℕ}

/-- Distance to the closest square other than the input itself. -/
def squareGap (N : ℕ) : ℕ :=
  min (N-(N-1).sqrt^2) ((N.sqrt+1)^2-N)

theorem squareGap_pos (hN : 0 < N) : 0 < squareGap N := by
  have hl := Nat.sqrt_le' (N-1)
  have hu : N < (N.sqrt+1)^2 := Nat.sqrt_lt'.mp (by omega)
  unfold squareGap
  omega

theorem squareGap_min (hd : 0 < d) (he : X^2+d=N ∨ N+d=X^2) : squareGap N ≤ d := by
  unfold squareGap
  rcases he with h|h
  · apply min_le_of_left_le
    have hl : X ≤ (N-1).sqrt := Nat.le_sqrt.mpr (by rw [← sq]; omega)
    have := Nat.pow_le_pow_left hl 2
    omega
  apply min_le_of_right_le
  have hu : N.sqrt < X := Nat.sqrt_lt'.mpr (by omega)
  have := Nat.pow_le_pow_left (show N.sqrt+1 ≤ X from hu) 2
  omega

theorem Near.test (h : Near M T c) : 3*squareGap (40000*c*T)*T^3 < M^6 := by
  obtain ⟨X,d,hd,hb,he⟩ := h.distance
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (squareGap_min hd he))) hb

theorem near_word {f W P n s ℓ t : ℕ} (hm : 2 ≤ M) (hr : r.Prime) (hq : q.Prime)
    (hrq : r < q) (hb : ∀ p ∈ M.primeFactors, p < r) (ha : a (M*r*q)=M*r*q)
    (ht : (Nat.digits 10 q).length=i+(Nat.digits 10 r).length)
    (hw : 0<f) (hp : P<10^n) (hW : W<10^f) (hs : s<10^ℓ)
    (hstart : 0<P ∨ 0<W) (he : r=copies P W f t*10^ℓ+s)
    (hlen : (Nat.digits 10 r).length=n+f*t+ℓ)
    (hsmall : i+((Nat.digits 10 (M+10)).length+(n+f+ℓ))*2+1 <
      (Nat.digits 10 r).length)
    (hgap : M^3 ≤ 10^i) :
    ∃ c : ℕ, 0 < c ∧ c ≤ 100 ∧
      3*squareGap (40000*c*10^(i/2))*(10^(i/2))^3 < M^6 ∧
      (M^24 ≤ 10^(7*i) → ∀ w : ℕ, c*10^(i/2) ≠ w^2) := by
  obtain ⟨hg,hA,lo,_⟩ := last_two_info hm hr hq hrq hb ha
  obtain ⟨_,_,x,y,hx,hy,h₁,h₂⟩ :=
    split_word hm hr hq hrq hb ha ht hw hp hW hs hstart he hlen hsmall
  obtain ⟨c,hc,hc',h⟩ :=
    near_by_length hg (by omega) (by omega) hgap hx hy h₁ h₂
  exact ⟨c,hc,hc',h.test,h.not_square hc⟩

end DecimalFixedPoint.Affine
