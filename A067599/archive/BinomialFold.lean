import OrderTerms

/-! # Short two-term multiples of a divisor of A * 10^D + 1 -/

namespace DecimalFixedPoint.PowerOrder

variable {A D H N j f b c x y R T : ℕ}

/-- The signs need not match when a power of A * 10^D is removed. -/
private theorem strip (hd : f ∣ A*10^D+1)
    (h : f ∣ x*(A*10^D)^j+y ∨ x*(A*10^D)^j ≡ y [MOD f])
    (hxy : 0<x+y) (hs : x+y < f) : x=y := by
  have hx : (x : ZMod f) = y ∨ (x : ZMod f) = -y := by
    have ha : ((A*10^D : ℕ) : ZMod f) = -1 := by
      have ht := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      rw [Nat.cast_add,Nat.cast_one] at ht
      exact eq_neg_iff_add_eq_zero.mpr ht
    have h₁ : ((x:ZMod f) * (-1)^j = -(y:ZMod f)) ∨ ((x:ZMod f)*(-1)^j = y) := by
      rcases h with h|h
      · left
        have ht := (ZMod.natCast_eq_zero_iff _ _).mpr h
        rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,ha] at ht
        exact eq_neg_iff_add_eq_zero.mpr ht
      right
      have ht := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
      rwa [Nat.cast_mul,Nat.cast_pow,ha] at ht
    rcases neg_one_pow_eq_or (ZMod f) j with he|he <;> rw [he] at h₁
    · simpa only [mul_one,or_comm] using h₁
    simpa only [mul_neg_one,neg_inj,neg_eq_iff_eq_neg,neg_neg] using h₁
  rcases hx with hx|hx
  · exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp hx).eq_of_lt_of_lt (by omega) (by omega)
  have he : f ∣ x+y := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,hx,neg_add_cancel]
  exact (Nat.le_of_dvd hxy he).not_gt.elim hs


private theorem places (hd : 0<D) (hh : H<D*N) (hw : D≤R+T+1) :
    ∃ j r t : ℕ, j≤N ∧ r≤R ∧ t≤T ∧ H+t=r+D*j := by
  have hm := Nat.mod_add_div H D
  have hv := Nat.mod_lt H hd
  have hu : H/D < N := (Nat.div_lt_iff_lt_mul hd).mpr (by rwa [mul_comm])
  by_cases hr : H%D ≤ R
  · exact ⟨H/D,H%D,0,by omega,hr,by omega,by omega⟩
  refine ⟨H/D+1,0,D-H%D,hu,by omega,by omega,?_⟩
  rw [mul_add,mul_one]
  omega

/-- Both a sum and a difference are covered. No primality test is required. -/
theorem binomial_fold (ha : 0<A) (hd : f ∣ A*10^D+1)
    (hc : 0<c) (hh : H<D*N) (hw : D≤R+T+1)
    (hs : c*10^R+b*A^N*10^T < f)
    (hf : f ∣ c*10^H+b ∨ c*10^H ≡ b [MOD f]) :
    ∃ j : ℕ, j≤N ∧ c*10^H=b*(A*10^D)^j := by
  have hD : 0<D := Nat.pos_of_mul_pos_right (Nat.zero_le H |>.trans_lt hh)
  obtain ⟨j,r,t,hj,hr,ht,he⟩ := places hD hh hw
  let M := A^j*10^t
  have hm : 0<M := by unfold M;positivity
  have h₁ : c*10^H*M=c*10^r*(A*10^D)^j := by
    unfold M
    rw [mul_pow,←pow_mul,show c*10^H*(A^j*10^t)=c*10^(H+t)*A^j by rw [pow_add];ring,
      he,pow_add]
    ring
  have hf' : f ∣ c*10^r*(A*10^D)^j+b*M ∨ c*10^r*(A*10^D)^j ≡ b*M [MOD f] := by
    rw [← h₁]
    rcases hf with hf|hf
    · left
      rw [←add_mul]
      exact dvd_mul_of_dvd_left hf _
    exact .inr (hf.mul_right M)
  have h₂ : c*10^r+b*M < f := by
    unfold M
    rw [← mul_assoc b]
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hr))
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ha hj))
        (Nat.pow_le_pow_right (by decide) ht))) hs
  have h₃ := strip hd hf' (by positivity) h₂
  refine ⟨j,hj,Nat.eq_of_mul_eq_mul_right hm ?_⟩
  rw [h₁,h₃,mul_right_comm b]


theorem binomial_period (ha : 0<A) (hne : ∀ r : ℕ, A ≠ 10^r) (hd : f ∣ A*10^D+1)
    (hw : D≤R+T+1) (hs : 10^R+A^N*10^T < f)
    (hh : 0<H) (hf : 10^H ≡ 1 [MOD f]) : D*N ≤ H := by
  by_contra! h
  obtain ⟨j,_,he⟩ := binomial_fold (b:=1) (c:=1) ha hd (by decide) h hw
    (by simpa only [one_mul] using hs) (.inr (by simpa only [one_mul] using hf))
  simp only [one_mul,mul_pow,← pow_mul] at he
  have hj : j ≠ 0 := by
    intro hj
    rw [hj,mul_zero,pow_zero,one_mul] at he
    have := Nat.pow_right_injective (by decide : 2 ≤ 10) he
    omega
  have h₁ : D*j ≤ H := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<10)).mp
    rw [he]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  apply independent hne hj (H-D*j)
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 10^(D*j))
  rw [← he,←pow_add,Nat.sub_add_cancel h₁]

theorem binomial_sum (ha : 0<A) (hd : f ∣ A*10^D+1) (hb : 0<b)
    (hc : 0<c) (hh : H<D*N) (hw : D≤R+T+1)
    (hs : c*10^R+b*A^N*10^T < f) (hb' : 2*b<f) (hf : f ∣ c*10^H+b) :
    ∃ j : ℕ, j≤N ∧ Odd j ∧ c*10^H=b*(A*10^D)^j := by
  obtain ⟨j,hj,he⟩ := binomial_fold ha hd hc hh hw hs (.inl hf)
  refine ⟨j,hj,?_,he⟩
  rcases Nat.even_or_odd j with hj'|hj'
  · have ht : ((A*10^D : ℕ) : ZMod f) = -1 := by
      have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      rw [Nat.cast_add,Nat.cast_one] at hz
      exact eq_neg_iff_add_eq_zero.mpr hz
    rw [he] at hf
    have hv := (ZMod.natCast_eq_zero_iff _ _).mpr hf
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,ht,hj'.neg_one_pow,mul_one] at hv
    have hdv : f ∣ 2*b := by rw [← ZMod.natCast_eq_zero_iff,two_mul,Nat.cast_add,hv]
    exact ((Nat.le_of_dvd (by positivity) hdv).not_gt hb').elim
  exact hj'

end DecimalFixedPoint.PowerOrder
