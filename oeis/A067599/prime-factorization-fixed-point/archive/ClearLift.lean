import ReadBlock

/-! # Lifting a small negative-offset congruence to an equality -/

namespace DecimalFixedPoint.Clear

variable {D k L p j r t G K U V T : ℕ}

theorem nearest (hk : 0 < k) (hd : k ≤ 2*D) :
    ∃ j r t, 0 < j ∧ j ≤ D/k+1 ∧ D+t = k*j+r ∧ 2*r ≤ k ∧ 2*t ≤ k := by
  have h := Nat.mod_add_div D k
  have h₀ := Nat.mod_lt D hk
  by_cases hr : 2*(D%k) < k
  · have hj : 0 < D/k := by
      by_contra! hn
      rw [Nat.eq_zero_of_le_zero hn,mul_zero] at h
      omega
    exact ⟨D/k,D%k,0,hj,by omega,by omega,by omega,by omega⟩
  exact ⟨D/k+1,0,k-D%k,Nat.succ_pos _,le_rfl,by rw [Nat.mul_succ];omega,by omega,by omega⟩

private theorem room {A B : ℕ} (ha : A < 10^L) (hb : B ≤ 10^(2*L)) (hj : j ≤ T)
    (hp : 10^(k-1) ≤ p) (ht : 2*t ≤ k) (hw : 2*L+4*L*T+1 < k) :
    A*B^j*10^t < p := by
  have hs : A*B^j*10^t < 10^(L+2*L*j+t) := by
    rw [pow_add,pow_add,pow_mul]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_le ha
      (Nat.pow_le_pow_left hb _) (by positivity)) (by positivity)
  have h₁ := Nat.mul_le_mul_left (2*L) hj
  have h₂ : 4*L*T = 2*(2*L*T) := by ring
  exact (hs.trans_le (Nat.pow_le_pow_right (by decide : 0 < 10)
    (by omega : L+2*L*j+t ≤ k-1))).trans_le hp

theorem lifted (hg : G < 10^L) (hk : K < 10^L) (hu : U ≤ 10^(2*L)) (hv : V ≤ 10^(2*L))
    (hp : 10^(k-1) ≤ p) (h₀ : 0 < k) (hd : k ≤ 2*D) (hT : D/k+1 ≤ T)
    (hw : 2*L+4*L*T+1 < k) (ha : K*10^D ≡ G [MOD p]) (hb : U*10^k ≡ V [MOD p]) :
    ∃ j, 0 < j ∧ j ≤ T ∧ K*10^D*V^j = G*(U*10^k)^j := by
  obtain ⟨j,r,t,hj,hj',he,hr,ht⟩ := nearest h₀ hd
  have hs := hj'.trans hT
  have h₁ : K*10^D*(U^j*10^t) = K*(U*10^k)^j*10^r := by
    calc
      _ = K*U^j*10^(D+t) := by rw [pow_add];ring
      _ = _ := by rw [he,pow_add,mul_pow,←pow_mul];ring
  have h₂ := ha.mul_right (U^j*10^t)
  rw [h₁,←mul_assoc G] at h₂
  have h₃ := (((hb.pow j).mul_left K).mul_right (10^r)).symm.trans h₂
  have h₄ := h₃.eq_of_lt_of_lt (room hk hv hs hp hr hw) (room hg hu hs hp ht hw)
  refine ⟨j,hj,hs,?_⟩
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (10:ℕ)^t)
  calc
    _ = K*V^j*10^r*10^(k*j) := by
      rw [mul_assoc (K*V^j),←pow_add,add_comm r,←he,pow_add]
      ring
    _ = _ := by rw [h₄,mul_pow,←pow_mul];ring

end DecimalFixedPoint.Clear
