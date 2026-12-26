import LocalObstruction

/-! # Testing a zero of the integer used for the digit bound -/

namespace DecimalFixedPoint.Affine

variable {M A d i j u w : ℕ} {v : ℤ}

/-- i-j=t-dk. The exponent after replacing X by 10 X is i+1-j-d. -/
def Pass (A d i j : ℕ) : Prop :=
  (i+1 ≤ j+d ∧ d%2=0) ∨
    (j+d < i+1 ∧ Possible A d (i+1-(j+d)))

private theorem scaled (hM : 0<M) (hu : 0<u) (he : evalAt M A d i j u v=0) :
    ∃ w : ℕ, 0<w ∧
      Balance d (10^(i+1)*M*A*w^(d+1)) (10^(i+1)*(M+100)*w^d*u)
        (10^(j+d)*M*u^(d+1)) := by
  unfold evalAt at he
  have hv : v < 0 := by
    by_contra! h
    exact (ne_of_gt (by positivity)) he
  let y := v.natAbs
  have hy : 0<y := Int.natAbs_pos.mpr hv.ne
  have hy' : v=-(y:ℤ) := by omega
  rw [hy',neg_pow,neg_one_pow_eq_pow_mod_two] at he
  refine ⟨10*y,by positivity,?_⟩
  rcases (show d%2=0 ∨ d%2=1 by omega) with h₀|h₁
  · refine .inl ⟨h₀,?_⟩
    rw [h₀,pow_zero] at he
    zify
    rw [mul_pow,mul_pow,pow_add 10 j]
    linear_combination -(10:ℤ)^d*he
  · refine .inr ⟨h₁,?_⟩
    rw [h₁,pow_one] at he
    zify
    rw [mul_pow,mul_pow,pow_add 10 j]
    linear_combination (10:ℤ)^d*he

private theorem small_scale (hM : 100≤M) (hA : 4≤A)
    (hu : 0<u) (hw : 0<w) (hd : 1≤d) (ht : i+1≤j+d)
    (he : 10^(i+1)*M*A*w^(d+1)+10^(j+d)*M*u^(d+1)=10^(i+1)*(M+100)*w^d*u) :
    False := by
  have hm : 0<M := by omega
  have hl : M*A*w < (M+100)*u := by
    apply Nat.lt_of_mul_lt_mul_left (a:=10^(i+1)*w^d)
    calc
      _ = 10^(i+1)*M*A*w^(d+1) := by ring
      _ < 10^(i+1)*(M+100)*w^d*u := by rw [← he];exact Nat.lt_add_of_pos_right (by positivity)
      _ = _ := by ring
  have hwu : 2*w<u := by
    apply Nat.lt_of_mul_lt_mul_left (a:=M+100)
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right w
      (show (M+100)*2 ≤ M*A from (show (M+100)*2 ≤ M*4 by omega).trans
        (Nat.mul_le_mul_left M hA))).trans_lt hl
  have hpow : (M+100)*w^d ≤ M*u^d := by
    have h2 := Nat.le_self_pow (by omega : d ≠ 0) 2
    apply le_trans _ (Nat.mul_le_mul_left M (Nat.pow_le_pow_left hwu.le d))
    rw [mul_pow,← mul_assoc]
    exact Nat.mul_le_mul_right _ ((show M+100 ≤ M*2 by omega).trans (Nat.mul_le_mul_left _ h2))
  have hs : 10^(i+1)*(M+100)*w^d*u ≤ 10^(j+d)*M*u^(d+1) := by
    rw [mul_assoc (10^(i+1)) (M+100),pow_succ u d,
      ← mul_assoc (10^(j+d)*M),mul_assoc (10^(j+d)) M]
    exact Nat.mul_le_mul_right u (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<10) ht) hpow)
  have hx : 0<10^(i+1)*M*A*w^(d+1) := by positivity
  omega

theorem pass_of_zero (hg : Good M) (hM : 100≤M) (hA : 4≤A)
    (hu : 0<u) (hd : 1≤d) (he : evalAt M A d i j u v=0) : Pass A d i j := by
  obtain ⟨w,hw,hs⟩ := scaled (by omega : 0<M) hu he
  rcases le_or_gt (i+1) (j+d) with ht|ht
  · rcases hs with ⟨h₀,_⟩ | ⟨_,h₁⟩
    · exact .inl ⟨ht,h₀⟩
    exact (small_scale hM hA hu hw hd ht h₁).elim
  refine .inr ⟨ht,possible_of_rescaled (u:=u) (w:=w) hg (by omega) (by omega) hu hw
    (by omega) ?_⟩
  unfold Rescaled
  apply Balance.cancel (T:=10^(j+d)) (by positivity)
  rw [show 10^(i+1)=10^(j+d)*10^(i+1-(j+d)) by rw [← pow_add,Nat.add_sub_of_le ht.le]] at hs
  simpa only [mul_assoc] using hs

theorem fail_of_digit (ha : A%5=2 ∨ A%5=3) (ho : d%2=1) :
    ¬ Pass A d i j := by
  rintro (⟨_,h⟩ | ⟨_,_,h,_⟩)
  · omega
  have := (h (by omega) ho).1
  omega

end DecimalFixedPoint.Affine
