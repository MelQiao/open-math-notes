import AffinePaths

/-! # Large values of the slope force a single nontrivial coordinate -/

namespace DecimalFixedPoint.Affine

variable {M J K A C d l m x y z i : ℕ}

private theorem odd_square (ho : M%2 = 1) : M^2 ≡ 1 [MOD 4] := by
  rw [Nat.ModEq,pow_two,Nat.mul_mod]
  have : M%4=1 ∨ M%4=3 := by omega
  rcases this with h|h <;> rw [h]

private theorem four (hm : M%2=1) (hj : J%2=1) (he : d%2=0) :
    ¬4 ∣ M+100+M*(M*J)^d := by
  have ht : (M*J)^d ≡ 1 [MOD 4] := by
    have hd : d=2*(d/2) := by omega
    have ho : (M*J)%2=1 := by rw [Nat.mul_mod,hm,hj]
    rw [hd,pow_mul]
    simpa only [one_pow] using (odd_square ho).pow (d/2)
  have ht' := (ht.mul_left M).add_left (M+100)
  intro hd
  have := Nat.modEq_zero_iff_dvd.mp (ht'.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  omega

private theorem bound_Q (hm : 0 < M) (hj : 1 ≤ J) (hd : 3 ≤ d) :
    M^4 ≤ M*(M*J)^d := by
  rw [show M^4=M*M^3 by ring]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right hm hd).trans
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right M hj) _))

private theorem small_impossible (hm : 100*A+100 < M) (hj : 1 ≤ J)
    (hk : K ≤ A) (hd : 3 ≤ d) (hz : 0 < z)
    (hx : x ≤ 10*A^3*z) (hy : y ≤ A^3)
    (hb : Balance d (K*x) ((M+100)*y) (M*(M*J)^d*z)) : False := by
  have ht : M*(M*J)^d*z ≤ K*x+(M+100)*y := by
    rcases hb with ⟨_,h⟩|⟨_,h⟩ <;> omega
  have h0 : 0 < M := by omega
  have ha : 2*A^3 < M^3 := by
    have h1 := Nat.pow_lt_pow_left (by omega : 2*A < M) (by decide : 3 ≠ 0)
    rw [mul_pow] at h1
    omega
  have h1 : (10*K+M+100)*A^3 < M^4 := by
    calc
      _ ≤ 2*M*A^3 := Nat.mul_le_mul_right _ (by omega)
      _ = M*(2*A^3) := by ring
      _ < M*M^3 := Nat.mul_lt_mul_of_pos_left ha h0
      _ = M^4 := by ring
  have hu := Nat.le_mul_of_pos_right (A^3) hz
  have h2 := (Nat.mul_le_mul_right z (bound_Q h0 hj hd)).trans (ht.trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ (hy.trans hu))))
  rw [show K*(10*A^3*z)+(M+100)*(A^3*z)=(10*K+M+100)*A^3*z by ring] at h2
  exact (Nat.mul_lt_mul_of_pos_right h1 hz).not_ge h2

private theorem pow_small (hc : 2^C ≤ A) (hl : l ≤ 5) (hi : i ≤ C) : l^i ≤ A^3 := by
  refine (Nat.pow_le_pow_left hl i).trans ((Nat.pow_le_pow_right (by decide : 0 < 5) hi).trans ?_)
  have ht := Nat.pow_le_pow_left (by decide : 5 ≤ 2^3) C
  rw [← pow_mul,mul_comm, pow_mul] at ht
  exact ht.trans (Nat.pow_le_pow_left hc _)

private theorem cross_bound (ha : 1 ≤ A) (hd : 3 ≤ d) (hl : l ≤ 5) (hm : 2 ≤ m) :
    l^i ≤ 10*A^3*(m^(d*i)) := by
  have h := (Nat.pow_le_pow_left hm 3).trans (Nat.pow_le_pow_right (by omega) hd)
  have hx : l ≤ m^d := by omega
  rw [pow_mul]
  exact (Nat.pow_le_pow_left hx i).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem large_shape (hm : 100*A+100 < M) (hj : 1 ≤ J) (hk : K ≤ A)
    (hmo : M%2=1) (hjo : J%2=1)
    (hl : 2 ≤ l) (hl' : l ≤ 5) (hn : 2 ≤ m) (hn' : m ≤ 5)
    (hc : 2^C ≤ A) (hd : 3 ≤ d) (hs : Shape l m C d x y z)
    (hb : Balance d (K*x) ((M+100)*y) (M*(M*J)^d*z)) :
    x=1 ∧ z=1 ∧ Solo m C d y ∧ d%2=1 ∧ 1 < y := by
  have ha := (by positivity : 0 < 2^C).trans_le hc
  have hq := bound_Q (by omega : 0 < M) hj hd
  have hq' : M+100 < M*(M*J)^d := by
    have h₁ := Nat.mul_le_mul_right M (by omega : 3 ≤ M)
    have h₂ := Nat.pow_le_pow_right (by omega : 0 < M) (by decide : 2 ≤ 4)
    rw [pow_two] at h₂
    omega
  have h1 := small_impossible (x:=x) (y:=y) (z:=z) hm hj hk hd
  have h2 : 1 ≤ A^3 := by have := Nat.le_self_pow (by decide : 3 ≠ 0) A;omega
  cases hs with
  | mid y hy =>
    refine ⟨rfl,rfl,hy,?_⟩
    rw [mul_one,mul_one] at hb
    have hty : 1 < y := by
      by_contra! he
      have h₃ := Nat.mul_le_mul_left (M+100) he
      rcases hb with ⟨_,h⟩|⟨_,h⟩ <;> omega
    rcases hb with ⟨_,h⟩|⟨he,h⟩
    · omega
    exact ⟨he,hty⟩
  | low i =>
    have hi : i ≤ 1 := by
      have ht := hb
      rw [mul_one,mul_one] at ht
      rcases ht with ⟨he,h⟩ | ⟨_,h⟩
      · by_contra! hi
        apply four hmo hjo he
        rw [← h]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
          (dvd_trans (by decide : 4 ∣ 10^2) (pow_dvd_pow 10 (by omega))) _) _
      omega
    have ht := Nat.mul_le_mul (pow_small hc hl' le_rfl) (Nat.pow_le_pow_right (by decide : 0 < 10) hi)
    exact False.elim (h1 (by decide) (by omega) h2 hb)
  | high i =>
    have hz : 0 < l^(d*C)*10^i := by positivity
    have hh := Nat.le_mul_of_pos_right (10*A^3) hz
    exact False.elim (h1 hz (by omega) h2 hb)
  | left j _ ht _ =>
    have hj' := Nat.lt_of_mul_lt_mul_left
      ((Nat.mul_le_mul_right j (Nat.le_succ d)).trans_lt ht)
    have hx := pow_small hc hl' (Nat.sub_le C ((d+1)*j/d))
    exact False.elim (h1 (by decide) (by omega) (pow_small hc hn' hj'.le) hb)
  | right j _ ht =>
    have hj' := Nat.lt_of_mul_lt_mul_left
      ((Nat.mul_le_mul_right j (Nat.le_succ d)).trans_lt ht)
    have hz : 0 < l^(d*C-(d+1)*j) := by positivity
    have hh := Nat.le_mul_of_pos_right (10*A^3) hz
    exact False.elim (h1 hz (by omega) (pow_small hc hn' hj'.le) hb)
  | up i =>
    have hℓ := pow_small hc hl' le_rfl
    have ht : l ≤ m^d := by
      have := (Nat.pow_le_pow_left hn 3).trans (Nat.pow_le_pow_right (by omega) hd)
      omega
    have hx := Nat.mul_le_mul hℓ (Nat.pow_le_pow_left ht i)
    rw [← pow_add,← pow_mul] at hx
    exact False.elim (h1 (by positivity)
      (hx.trans (Nat.mul_le_mul_right _ (by omega))) h2 hb)
  | down i =>
    have ht := cross_bound (i:=i) ha hd hn' hl
    have hx := Nat.pow_le_pow_right (by omega : 0 < l)
      (Nat.mul_le_mul_left d (Nat.le_add_left i C))
    exact False.elim (h1 (by positivity)
      (ht.trans (Nat.mul_le_mul_left _ hx)) h2 hb)

end DecimalFixedPoint.Affine
