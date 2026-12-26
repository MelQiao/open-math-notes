import SplitCurve

/-! # A nearby square with one of at most one hundred possible coefficients -/

namespace DecimalFixedPoint.Affine

variable {M A x y T k u v b c X : ℕ}

def Near (M T c : ℕ) : Prop :=
  ∃ X y v k : ℕ, 0 < y ∧ 50*T*y < M^2 ∧ v^2 ≤ y ∧ k ≤ 100 ∧
    X^2+400*k*v^2=40000*c*T+y^2*v^2 ∧ X^2 ≠ 40000*c*T

private theorem near_curve (hy : 0 < y) (hs : 50*T*y < M^2) (hv : 0 < v)
    (hb : y=v^2*b) (hk : k=b*c) (hk' : k ≤ 100) (hd : y^2 ≠ 400*k)
    (he : c*u^2+100*b*v^2=10000*T+b*u*v^3) : Near M T c := by
  let Z := 2*(c:ℤ)*u-b*(v:ℤ)^3
  refine ⟨Z.natAbs,y,v,k,hy,hs,Nat.le_of_dvd hy ⟨b,hb⟩,hk',?_,?_⟩
  · rw [hb,hk]
    zify
    rw [sq_abs]
    unfold Z
    linear_combination curve_square he
  intro hz
  apply curve_distinct hv hb hk hd he
  zify at hz
  rw [sq_abs] at hz
  exact hz

theorem split_near (hg : Good M) (ha : 0 < A) (hl : 100*A < M)
    (ht : M^3 ≤ 10*T^2)
    (hc : M.Coprime T) (hs : x+y=T*(M+100)) (hp : x*y=M^2*A)
    (ho : y ≤ x) (hy : 0 < y) :
    ∃ c : ℕ, 0 < c ∧ c ≤ 100 ∧ Near M T c := by
  have hm : 0 < M := by omega
  obtain ⟨h₁,h₂⟩ := small_root hm hl ht hs hp ho
  obtain ⟨k,hk,hk',hkA,he,hf⟩ := small_parameter ha hl h₂ hs hp
  have hd := parameter_distinct hg hk hk' he
  obtain ⟨u,v,a,b,hm',_,hb,hb',_⟩ :=
    separate_roots hm (by rw [hs]; exact hc.mul_right hg.coprime) hp
  have hv : 0 < v := Nat.pos_of_ne_zero (by intro h; simp [hm',h] at hm)
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by intro h; simp [hb,h] at hy)
  have hbk : b ∣ k := by
    rw [← hb'] at hkA
    apply (Nat.dvd_add_iff_left (show b ∣ M*(a*b) from
      dvd_mul_of_dvd_right (dvd_mul_left _ _) _)).mpr
    rw [hkA]
    exact dvd_add (dvd_mul_of_dvd_right ⟨_,hb.trans (mul_comm _ _)⟩ _)
      (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  obtain ⟨c,hkc⟩ := hbk
  refine ⟨c,Nat.pos_of_ne_zero (by intro h; simp [hkc,h] at hk),?_,?_⟩
  · exact (Nat.le_of_dvd hk ⟨b,hkc.trans (mul_comm _ _)⟩).trans hk'
  exact near_curve hy h₁ hv hb hkc hk' hd (scaled_curve hm' hv hb0 hb hkc hf)

end DecimalFixedPoint.Affine
