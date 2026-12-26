import AffineHeight

/-! # Limits on repeated blocks, including blocks with leading zeroes -/

namespace DecimalFixedPoint.Affine

variable {M A p W s i j w t r L a c d x y ℓ : ℕ} {b : ℤ}

/-- Append t copies of the width-w word W to p. -/
def copies (p W w : ℕ) : ℕ → ℕ
  | 0 => p
  | k+1 => copies p W w k*10^w+W

private theorem telescope (p W w t : ℕ) :
    (10^w-1:ℤ)*copies p W w t =
      ((p:ℤ)*(10^w-1)+W)*((10:ℤ)^w)^t-W := by
  induction t with
  | zero => rw [copies]; ring
  | succ t ih =>
    rw [copies]
    push_cast
    linear_combination (10:ℤ)^w * ih

theorem description (hw : 0 < w) (hp : p < 10^i) (hW : W < 10^w)
    (hs : s < 10^j) (hstart : 0 < p ∨ 0 < W)
    (hr : r=copies p W w t*10^j+s) (hlen : (Nat.digits 10 r).length=i+w*t+j) :
    ∃ (a c : ℕ) (b : ℤ), (c:ℤ)*r=(a:ℤ)*shift r+b ∧ 0<a ∧
      a≤10^(i+w+j) ∧ b.natAbs≤10^(i+w+j) ∧ c≤10^(i+w+j) := by
  let A := p*(10^w-1)+W
  let C := 10^i*(10^w-1)
  let B := (10:ℤ)^i*(((10:ℤ)^w-1)*s-W*10^j)
  have hh : 1 < 10^w := Nat.one_lt_pow hw.ne' (by decide)
  have hd := Nat.sub_le (10^w) 1
  have he : 10^i*10^w ≤ 10^i*10^w*10^j := Nat.le_mul_of_pos_right _ (by positivity)
  refine ⟨A,C,B,?_,?_,?_,?_,?_⟩
  · unfold shift
    rw [hlen,pow_add,pow_add,pow_mul,hr]
    unfold A B C
    rw [Int.natCast_mul,Int.natCast_sub hh.le]
    push_cast [Int.natCast_sub hh.le]
    linear_combination (10:ℤ)^i*10^j * telescope p W w t
  · unfold A
    rcases hstart with h|h
    · have := Nat.mul_pos h (show 0 < 10^w-1 by omega)
      omega
    · omega
  · rw [pow_add,pow_add]
    refine le_trans ?_ he
    calc
      _ ≤ p*10^w+10^w := Nat.add_le_add (Nat.mul_le_mul_left _ hd) hW.le
      _ = (p+1)*10^w := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hp
  · have h₁ := Nat.mul_le_mul hd hs.le
    have h₂ := Nat.mul_le_mul_right (10^j) hW.le
    have ht : (((10:ℤ)^w-1)*s-W*10^j).natAbs ≤ 10^w*10^j := by
      have hv : ((10:ℤ)^w-1)*s = ((10^w-1:ℕ)*s:ℕ) := by
        rw [Int.natCast_mul,Int.natCast_sub hh.le]
        push_cast
        rfl
      rw [hv,show (W:ℤ)*10^j=((W*10^j:ℕ):ℤ) by push_cast; rfl]
      omega
    unfold B
    rw [Int.natAbs_mul,Int.natAbs_pow,show (10:ℤ).natAbs=10 from rfl,pow_add,pow_add,mul_assoc]
    exact Nat.mul_le_mul_left _ ht
  · rw [pow_add,pow_add]
    exact (Nat.mul_le_mul_left _ hd).trans he

theorem flat (hf : Free M A) (hm : 110 ≤ M) (hm' : M < 10^10)
    (hA : 100*A+100 < M) (hr : 0 < r)
    (hb : M*r-10 ∣ M+10*shift r*(10*M*A*shift r+(M+100)))
    (h : (c:ℤ)*r=(a:ℤ)*shift r+b) (ha : 0<a)
    (ha' : a ≤ 10^ℓ) (hb' : b.natAbs ≤ 10^ℓ) (hc' : c ≤ 10^ℓ) :
    (Nat.digits 10 r).length ≤ 2*ℓ+31 := by
  have ht := same hf hm hm' hA hr hb h ha ha' hb' hc'
  unfold shift at ht
  rw [← pow_mul,← pow_add] at ht
  by_contra! he
  exact (not_le.mpr ht) (Nat.pow_le_pow_right (by decide) (by omega))

end DecimalFixedPoint.Affine
