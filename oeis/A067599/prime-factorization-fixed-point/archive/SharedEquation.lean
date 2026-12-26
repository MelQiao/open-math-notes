import SharedHeight

/-! # Applying the two competing estimates to the common-prefix equation -/

namespace DecimalFixedPoint.Shared

variable {M N A C k z S T m Z : ℤ} {j : ℕ}

theorem exclude_square (hM : 3200 < M) (hN : 3200 < N) (hA : 31 ≤ A)
    (hC : 31 ≤ C) (ha : A ≤ M) (hc : C ≤ N)
    (hm : M ≤ 20000*A) (hz : 0 < z) (hk : 0 < k) (hkz : 10*k*z < M)
    (hne : N ≠ M) (hS : 1 ≤ S) (hj : 2 ≤ j)
    (hT : 100*((M*N)^9)^3 ≤ T)
    (h₁ : ((M*N)^9)^(4*j)*S ≤ T^j) (h₂ : ((M*N)^9)^(4*j)*T^j ≤ T^2*S)
    (h₃ : ((M*N)^9)^(4*j) ≤ T) (h₄ : ((M*N)^9)^(8*j-1) < m)
    (hmS : m ∣ S) (hmT : m ∣ T) :
    let δ := z*(N-M)
    let u := M*N*A+10*k*δ
    let v := -(z*M*N*C)
    let w := 10*δ
    let g := 10*z*M*N*k*C
    let f := z*M*k*(N+100)
    let h := z*M*N*k
    let Q := u*v+2*δ*g
    let R := -4*δ*g*(u*v+δ*g)
    let J := u^2*(2*u*w+4*δ*f)
    let K := 2*u^2*v*w
    let E := u^2*(w^2+4*δ*h)
    0 < u → Z^2 ≠ S^2*((u^2*T+Q)^2+R)+S*(J*T+K)+E := by
  intro δ u v w g f h Q R J K E hu he
  have pm : 0 < M := by omega
  have pn : 0 < N := by omega
  have pc : 0 < C := by omega
  have hX : 1000 ≤ M*N :=
    le_trans (by omega : 1000 ≤ M) (le_mul_of_one_le_right pm.le (by omega))
  have hH : 1000 ≤ (M*N)^9 := hX.trans (le_self_pow₀ (by omega) (by decide))
  have hv : v < 0 := by unfold v;exact neg_neg_of_pos (by positivity)
  have hg : g = -10*k*v := by unfold g v;ring
  obtain ⟨hd,pu,pv,pw,pg,pf,ph⟩ := input_size hM hN hA hC ha hc hz hk hkz
  have pg' : |g| ≤ (M*N)^2 := by rw [hg];exact pg
  obtain ⟨hP,hQ,hR,hJ,hK,hE,hw,hl,hr,hW⟩ :=
    coefficient_size (by omega : 8 ≤ M*N) hd pu pv pw pg' pf ph
  have ho : Obstruction Q (u*v) J (u^2*K) (4*(u^2)^2*E) := by
    unfold Q
    rw [hg]
    exact obstruct_input hM hN hA hm hz hk hkz hne hu hv rfl
  have hp : 1 ≤ u^2 := by
    simpa using pow_le_pow_left₀ (show (0:ℤ) ≤ 1 by decide) (show 1 ≤ u by omega) 2
  exact incompatible hH hT hS hp hP hQ hR hJ hK hE hw hl hr hW he ho hj
    h₁ h₂ h₃ h₄ hmS hmT

end DecimalFixedPoint.Shared
