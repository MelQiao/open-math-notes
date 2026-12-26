import SharedSpecial

/-! # Bounds from the shortened prefixes -/

namespace DecimalFixedPoint.Shared

variable {M N A C z k u v : ℤ}

private theorem product_ratio (hM : 3200 < M) (hN : 3200 < N) (hA : 31 ≤ A)
    (hm : M ≤ 20000*A) (hz : 0 < z) (hk : 0 < k) (hkz : 10*k*z < M) :
    z*(N-M)*(z*M*N*k) ≤ 9*(M*N*A)^2 := by
  have pm : 0 < M := by omega
  have pn : 0 < N := by omega
  have hm' : M ≤ 900*A^2 := by
    linarith only [hm,hA,mul_le_mul_of_nonneg_right hA (by omega : 0 ≤ A)]
  have h₁ : 100*z^2*k ≤ M^2 := by
    calc
      _ ≤ 100*z^2*k^2 := by
        gcongr
        exact le_self_pow₀ (by omega) (by decide)
      _ = (10*k*z)^2 := by ring
      _ ≤ M^2 := by gcongr
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < 100 by decide)
  calc
    _ ≤ 100*(z*N*(z*M*N*k)) := by gcongr;omega
    _ = 100*z^2*k*(M*N^2) := by ring
    _ ≤ M^2*(M*N^2) := by gcongr
    _ = M*(M^2*N^2) := by ring
    _ ≤ 900*A^2*(M^2*N^2) := by gcongr
    _ = _ := by ring

theorem obstruct_input (hM : 3200 < M) (hN : 3200 < N) (hA : 31 ≤ A)
    (hm : M ≤ 20000*A) (hz : 0 < z) (hk : 0 < k) (hkz : 10*k*z < M)
    (hne : N ≠ M) (pu : 0 < u) (hv : v < 0)
    (hu : u=M*N*A+10*k*(z*(N-M))) :
    let δ := z*(N-M)
    let w := 10*δ
    let f := z*M*k*(N+100)
    let h := z*M*N*k
    Obstruction (u*v+2*δ*(-10*k*v)) (u*v) (u^2*(2*u*w+4*δ*f))
      (u^2*(2*u^2*v*w)) (4*(u^2)^2*(u^2*(w^2+4*δ*h))) := by
  have pm : 0 < M := by omega
  have pn : 0 < N := by omega
  have pk : 1 ≤ k := by omega
  have hb : 3200*M ≤ M*N*k := calc
    _ ≤ N*M := by gcongr
    _ = M*N := mul_comm _ _
    _ ≤ _ := le_mul_of_one_le_right (by positivity) pk
  refine specialize hu rfl pu hv hk (mul_ne_zero hz.ne' (sub_ne_zero.mpr hne))
    (by positivity) ?_ ?_
  · linarith only [mul_pos hz (show 0 < 25*(N-M)+M*N*k by omega)]
  · intro _
    refine ⟨?_,?_,?_, product_ratio hM hN hA hm hz hk hkz⟩
    · calc
        _ ≤ 30*(10*k*(z*N)) := by gcongr;omega
        _ = 10*k*z*(30*N) := by ring
        _ ≤ M*(30*N) := by gcongr
        _ = M*N*30 := by ring
        _ ≤ _ := by gcongr;omega
    · have h₁ : 2500*(N-M) ≤ M*N*k := by
        calc
          _ ≤ 2500*N := by gcongr;omega
          _ ≤ M*N := by gcongr;omega
          _ ≤ _ := le_mul_of_one_le_right (by positivity) pk
      linarith only [mul_le_mul_of_nonneg_left h₁ hz.le]
    · linarith only [mul_le_mul_of_nonneg_left (show M+100 ≤ 2*M by omega)
        (show 0 ≤ z*k*N by positivity)]

theorem input_size (hM : 3200 < M) (hN : 3200 < N) (hA : 31 ≤ A)
    (hC : 31 ≤ C) (ha : A ≤ M) (hc : C ≤ N) (hz : 0 < z) (hk : 0 < k)
    (hkz : 10*k*z < M) :
    let X := M*N
    let δ := z*(N-M)
    let U := M*N*A+10*k*δ
    let V := -(z*M*N*C)
    |δ| ≤ X^2 ∧ |U| ≤ X^2 ∧ |V| ≤ X^2 ∧ |10*δ| ≤ X^2 ∧
    |-10*k*V| ≤ X^2 ∧ |z*M*k*(N+100)| ≤ X^2 ∧ |z*M*N*k| ≤ X^2 := by
  have pm : 0 < M := by omega
  have pn : 0 < N := by omega
  have pa : 0 < A := by omega
  have pc : 0 < C := by omega
  have hk' : 1 ≤ k := by omega
  have h₁ : 10*z ≤ M := by linarith only [hkz,mul_le_mul_of_nonneg_right hk' hz.le]
  have h₂ : z ≤ M := by omega
  have h₇ : k*z ≤ M := by linarith only [hkz,pm]
  have h₃ : M ≤ M*N := le_mul_of_one_le_right pm.le (by omega)
  have h₄ : N ≤ M*N := le_mul_of_one_le_left pn.le (by omega)
  have h₅ : |N-M| ≤ M*N := abs_le.mpr (by omega)
  have hu : |10*k*(z*(N-M))| ≤ M*(M*N) := by
    rw [← mul_assoc,abs_mul,abs_of_pos (by positivity : 0 < 10*k*z)]
    gcongr
  have hv : |10*(z*(N-M))| ≤ (M*N)^2 := by
    rw [← mul_assoc,abs_mul,abs_of_pos (by positivity : 0 < 10*z),sq]
    exact mul_le_mul (by omega) h₅ (abs_nonneg _) (by positivity)
  dsimp only
  refine ⟨?_,?_,?_,hv,?_,?_,?_⟩
  · rw [abs_mul,abs_of_pos hz,sq]
    exact mul_le_mul (by omega) h₅ (abs_nonneg _) (by positivity)
  · refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by positivity : 0 < M*N*A)]
    have h₆ : 2*M ≤ M*N := by
      rw [mul_comm M N];gcongr;omega
    linarith only [hu,mul_le_mul_of_nonneg_left ha (show 0 ≤ M*N by positivity),
      mul_le_mul_of_nonneg_right h₆ (show 0 ≤ M*N by positivity)]
  · rw [abs_neg,abs_of_pos (by positivity : 0 < z*M*N*C)]
    calc
      _ ≤ M*M*N*N := by gcongr
      _ = _ := by ring
  · rw [show -10*k* -(z*M*N*C)=10*k*z*(M*N*C) by ring,abs_of_pos (by positivity)]
    calc
      _ ≤ M*(M*N*N) := by gcongr
      _ = _ := by ring
  · rw [abs_of_pos (by positivity : 0 < z*M*k*(N+100))]
    have h₆ : N+100 ≤ N^2 := by nlinarith only [hN]
    calc
      _ = k*z*(M*(N+100)) := by ring
      _ ≤ M*(M*N^2) := mul_le_mul h₇ (by gcongr) (by positivity) pm.le
      _ = _ := by ring
  · rw [abs_of_pos (by positivity : 0 < z*M*N*k)]
    calc
      _ = k*z*(M*N) := by ring
      _ ≤ M*N*(M*N) := mul_le_mul_of_nonneg_right (h₇.trans h₃) (by positivity)
      _ = _ := by ring

end DecimalFixedPoint.Shared
