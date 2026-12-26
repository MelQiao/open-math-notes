import SplitParameter

/-! # Separating the part of the prefix supported on each of the two roots -/

namespace DecimalFixedPoint.Affine

variable {M A x y T k u v b c : ℕ}

theorem separate_roots (hm : 0 < M) (hc : M.Coprime (x+y)) (hp : x*y=M^2*A) :
    ∃ u v a b : ℕ, M=u*v ∧ x=u^2*a ∧ y=v^2*b ∧ a*b=A ∧ u.Coprime v := by
  obtain ⟨u,w,hs,hl,hr⟩ := Nat.exists_coprime M y
  have hv := Nat.gcd_pos_of_pos_left y hm
  generalize M.gcd y = v at hl hr hv
  have hd : u ∣ x := by
    apply hs.dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_left hv
    rw [show v*(x*w)=x*y by rw [hr]; ring,hp,hl]
    exact ⟨(u*v)*A,by ring⟩
  have hvx : v.Coprime x := (Nat.coprime_add_iff_left
    (show v ∣ y by rw [hr]; exact dvd_mul_left _ _)).mp
      (hc.of_dvd_left (by rw [hl]; exact dvd_mul_left _ _))
  have huy : u.Coprime y := (Nat.coprime_add_iff_right hd).mp
    (hc.of_dvd_left (by rw [hl]; exact dvd_mul_right _ _))
  have hux : u^2 ∣ x := (huy.pow_left 2).dvd_of_dvd_mul_right (by
    rw [hp,hl]; exact ⟨v^2*A,by ring⟩)
  have hvy : v^2 ∣ y := (hvx.pow_left 2).dvd_of_dvd_mul_left (by
    rw [hp,hl]; exact ⟨u^2*A,by ring⟩)
  obtain ⟨a,ha⟩ := hux
  obtain ⟨b,hb⟩ := hvy
  refine ⟨u,v,a,b,hl,ha,hb,?_,huy.of_dvd_right (by rw [hr]; exact dvd_mul_left _ _)⟩
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hm 2)
  rw [hl,ha,hb] at hp
  rw [hl]
  linear_combination hp

theorem scaled_curve (hm : M=u*v) (hv : 0 < v) (hb : 0 < b) (hy : y=v^2*b)
    (hk : k=b*c) (he : 10000*T*y+M*y^2=k*M^2+100*y^2) :
    c*u^2+100*b*v^2=10000*T+b*u*v^3 := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < v^2*b by positivity)
  rw [hm,hy,hk] at he
  linear_combination -he

theorem curve_square (he : c*u^2+100*b*v^2=10000*T+b*u*v^3) :
    (2*(c:ℤ)*u-b*(v:ℤ)^3)^2+400*b*c*(v:ℤ)^2=40000*c*T+(b:ℤ)^2*v^6 := by
  zify at he
  linear_combination 4*(c:ℤ)*he

theorem curve_distinct (hv : 0 < v) (hy : y=v^2*b)
    (hk : k=b*c) (hd : y^2 ≠ 400*k)
    (he : c*u^2+100*b*v^2=10000*T+b*u*v^3) :
    (2*(c:ℤ)*u-b*(v:ℤ)^3)^2 ≠ 40000*c*T := by
  intro hx
  apply hd
  have h := curve_square he
  rw [hx] at h
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hv 2)
  rw [hy,hk]
  zify
  linear_combination -h

end DecimalFixedPoint.Affine
