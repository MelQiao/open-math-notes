import LocalHeight

/-! # A quadratic obstruction with a single prime at the end of the prefix -/

namespace DecimalFixedPoint.Affine

variable {B r M A T S P x u i j : ℕ} {v : ℤ}

theorem split_monic (hu : 0 < u) (hx : 0 < x) (hp : 0 < P)
    (he : x^2 + P*u^2 = S*x*u) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a+b=S ∧ a*b=P := by
  obtain ⟨l,k,hc,hl,hk⟩ := Nat.exists_coprime u x
  have hg := Nat.gcd_pos_of_pos_left x hu
  generalize u.gcd x = g at hl hk hg
  have he' : k^2+P*l^2=S*k*l := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hg 2)
    rw [hl,hk] at he
    linear_combination he
  have h1 : l = 1 := Nat.dvd_one.mp (by
    have h : l ∣ k^2 := (Nat.dvd_add_iff_left
      (dvd_mul_of_dvd_right (dvd_pow_self l (by decide : 2 ≠ 0)) P)).mpr
        (by rw [he']; exact dvd_mul_left _ _)
    exact (hc.pow_right 2).dvd_of_dvd_mul_left (by simpa only [mul_one] using h))
  rw [h1,one_pow,mul_one,mul_one] at he'
  have hpos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at he'; omega)
  have hlt : k < S := by
    apply Nat.lt_of_mul_lt_mul_right (a := k)
    rw [← sq]
    omega
  refine ⟨k,S-k,hpos,by omega,by omega,?_⟩
  rw [Nat.mul_sub,mul_comm k S,← he',sq]
  omega

private theorem quadratic (hM : 0 < M) (hA : 0 < A) (hu : 0 < u)
    (hT : 0 < T)
    (he : (M:ℤ)*u^2+10*(T:ℤ)^2*v*(10*M*A*v+((M:ℤ)+100)*u)=0) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a+b=(M+100)*T ∧ a*b=M^2*A := by
  have hv : v < 0 := by
    by_contra! h
    exact (ne_of_gt (by positivity)) he
  have hv' : 0 < v.natAbs := Int.natAbs_pos.mpr hv.ne
  have hx : v=-(v.natAbs:ℤ) := by omega
  apply split_monic hu (show 0<10*T*M*A*v.natAbs by positivity) (by positivity)
  rw [hx] at he
  zify
  push_cast at he
  linear_combination (M:ℤ)*A*he

private theorem collect (hr : r.Prime) (hr' : 100 < r)
    {a b z : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hs : a+b=(B*r+100)*10^z) (hp : a*b=(B*r)^2*A) :
    ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ r^2*s+t=(B*r+100)*10^z ∧ s*t=B^2*A := by
  have hd : ¬r ∣ a ∨ ¬r ∣ b := by
    by_contra! h
    have ht := (Nat.dvd_add h.1 h.2)
    rw [hs] at ht
    rcases hr.dvd_mul.mp ht with h₁|h₁
    · have hx := (Nat.dvd_add_iff_right (dvd_mul_left r B)).mpr h₁
      exact (not_le_of_gt hr') (Nat.le_of_dvd (by decide) hx)
    have := hr.dvd_of_dvd_pow h₁
    exact (not_le_of_gt (show 10 < r by omega)) (Nat.le_of_dvd (by decide) this)
  have hdiv : r^2 ∣ a*b := by
    rw [hp,mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hor : r^2 ∣ a ∨ r^2 ∣ b := by
    rcases hd with h|h
    · exact .inr (((hr.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_left hdiv)
    exact .inl (((hr.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_right hdiv)
  rcases hor with ⟨s,rfl⟩ | ⟨s,rfl⟩
  · refine ⟨s,b,by by_contra! h; simp [show s=0 by omega] at ha,hb,hs,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hr.pos 2)
    linear_combination hp
  refine ⟨s,a,by by_contra! h; simp [show s=0 by omega] at hb,ha,by omega,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hr.pos 2)
  linear_combination hp

theorem split_last (hg : Good (B*r)) (hM : 100 ≤ B*r) (hA : 4 ≤ A) (hA' : ¬10 ∣ A)
    (hr : r.Prime) (hr' : 100 < r) (hu : 0 < u)
    (he : evalAt (B*r) A 1 i j u v = 0) :
    ∃ z s t : ℕ, 0 < s ∧ 0 < t ∧ r^2*s+t=(B*r+100)*10^z ∧ s*t=B^2*A := by
  rcases pass_of_zero hg hM hA hu (by decide) he with ⟨_,h⟩|⟨h,hc,_⟩
  · omega
  obtain ⟨z,hz⟩ := hc hA'
  have hi : i=j+2*z := by omega
  have hz' : (10:ℤ)^(i+1)=10^j*10*((10:ℕ)^z:ℤ)^2 := by
    push_cast
    rw [← pow_mul,← pow_succ,← pow_add]
    congr 1
    omega
  unfold evalAt at he
  rw [hz'] at he
  obtain ⟨a,b,ha,hb,hs,hp⟩ := quadratic (show 0<B*r by omega) (show 0<A by omega)
    hu (show 0<10^z by positivity) (v:=v) (by
      apply mul_left_cancel₀ (show (10:ℤ)^j ≠ 0 by positivity)
      push_cast at he ⊢
      linear_combination he)
  exact ⟨z,collect hr hr' ha hb hs hp⟩

end DecimalFixedPoint.Affine
