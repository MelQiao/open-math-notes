import SharedConic

/-! # The integer square attached to shared final primes -/

namespace DecimalFixedPoint.Shared

section

variable {M N A C r s q R S Y k z T : ℤ}

private theorem eliminate (hz : Y = z*R) (hm : M*r = N*s+10*k*Y)
    (hc : A*R+r = C*S+s+k*q) (he : N*s*q = 10*q+((C*S+s)*10+1)*Y+1) :
    let B := N*s-10
    let δ := z*(N-M)
    δ*B^2+((M*N*A+10*k*δ)*Y-z*M*N*C*S+10*δ)*B =
      (10*z*M*N*k*C*S+z*M*k*(N+100))*Y+z*M*N*k := by
  dsimp
  linear_combination z*M*N*k*he - z*N*(N*s-10)*hm +
    z*N*M*(N*s-10)*hc + M*N*A*(N*s-10)*hz

variable {B δ u v w g f h : ℤ}

private theorem complete_square (he : δ*B^2+(u*(T*S)+v*S+w)*B = (g*S+f)*(T*S)+h) :
    let P := u^2
    let Q := u*v+2*δ*g
    let U := -4*δ*g*(u*v+δ*g)
    let J := u^2*(2*u*w+4*δ*f)
    let K := 2*u^2*v*w
    let E := u^2*(w^2+4*δ*h)
    (u*(2*δ*B+u*(T*S)+v*S+w))^2 =
      S^2*((P*T+Q)^2+U)+S*(J*T+K)+E := by
  dsimp
  linear_combination 4*δ*u^2*he

private theorem nonflat (hM : M ≠ 0) (hN : N ≠ 0) (hA : A ≠ 0) (hC : C ≠ 0)
    (hk : k ≠ 0) (hz : z ≠ 0) (hne : N ≠ M) :
    let δ := z*(N-M)
    let g := 10*z*M*N*k*C
    let u := M*N*A+10*k*δ
    let v := -(z*M*N*C)
    (-4*δ*g*(u*v+δ*g)) ≠ 0 := by
  dsimp
  rw [show (M*N*A+10*k*(z*(N-M)))* -(z*M*N*C)+z*(N-M)*(10*z*M*N*k*C) =
    -(M*N*A*z*M*N*C) by ring]
  have hd := sub_ne_zero.mpr hne
  simp [hM,hN,hA,hC,hk,hz,hd]

private theorem upper_root {k : ℤ} (hb : 0 < B) (hm : 0 < M) (hn : 0 < N)
    (ha : 0 < A) (hc : 0 < C) (hy : 0 < Y) (hs : 0 ≤ S) (hk : 0 < k) (hz : 0 < z)
    (he : δ*B^2+((M*N*A+10*k*δ)*Y-z*M*N*C*S+10*δ)*B =
      (10*z*M*N*k*C*S+z*M*k*(N+100))*Y+z*M*N*k) :
    0 < M*N*A+10*k*δ := by
  by_contra! hu
  have hd : δ < 0 := by
    by_contra! hh
    exact (not_lt_of_ge hu) (by positivity)
  have hv : (M*N*A+10*k*δ)*Y-z*M*N*C*S+10*δ ≤ 0 := by
    linarith only [mul_nonpos_of_nonpos_of_nonneg hu hy.le,hd,show 0 ≤ z*M*N*C*S by positivity]
  have hl := add_nonpos (mul_nonpos_of_nonpos_of_nonneg hd.le (sq_nonneg B))
    (mul_nonpos_of_nonpos_of_nonneg hv hb.le)
  rw [he] at hl
  exact (not_lt_of_ge hl) (by positivity)

end

variable {M N A C r s q R S Y k z T : ℕ}

/-- The leading quadratic in T is a genuine translate of a square. -/
theorem square_form (hc : Collision M N A C r s q R S Y k z T)
    (hN : 0 < N) (hA : 0 < A) (hC : 0 < C) (hY : 0 < Y) (hne : N ≠ M) (hB : 10 < N*s) :
    let B : ℤ := (N:ℤ)*s-10
    let δ : ℤ := (z:ℤ)*(N-(M:ℤ))
    let u : ℤ := (M:ℤ)*N*A+10*k*δ
    let v : ℤ := -((z:ℤ)*M*N*C)
    let w := 10*δ
    let g : ℤ := 10*(z:ℤ)*M*N*k*C
    let f : ℤ := (z:ℤ)*M*k*(N+100:ℤ)
    let h : ℤ := (z:ℤ)*M*N*k
    let Q := u*v+2*δ*g
    let U := -4*δ*g*(u*v+δ*g)
    let J := u^2*(2*u*w+4*δ*f)
    let K := 2*u^2*v*w
    let E := u^2*(w^2+4*δ*h)
    0 < u ∧ U ≠ 0 ∧ (u*(2*δ*B+u*Y+v*S+w))^2 =
      (S:ℤ)^2*((u^2*T+Q)^2+U)+S*(J*T+K)+E := by
  obtain ⟨hk,hz,hT,hM,hm,hr,he⟩ := hc
  have hz' : 0 < z := by by_contra! h;rw [hz,show z=0 by omega,zero_mul] at hY;omega
  have hM' : 0 < M := by omega
  have hv := eliminate (M:=(M:ℤ)) (N:=(N:ℤ)) (A:=(A:ℤ)) (C:=(C:ℤ)) (r:=(r:ℤ))
    (s:=(s:ℤ)) (q:=(q:ℤ)) (R:=(R:ℤ)) (S:=(S:ℤ)) (Y:=(Y:ℤ)) (k:=(k:ℤ)) (z:=(z:ℤ))
    (by exact_mod_cast hz) (by exact_mod_cast hm) (by exact_mod_cast hr) (by exact_mod_cast he)
  dsimp at hv ⊢
  have hB' : 10 < (N:ℤ)*s := by exact_mod_cast hB
  refine ⟨upper_root (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hv,?_⟩
  constructor
  · apply nonflat <;> omega
  · rw [hT,Nat.cast_mul] at hv ⊢
    apply complete_square
    rw [neg_mul,← sub_eq_add_neg]
    exact hv

end DecimalFixedPoint.Shared
