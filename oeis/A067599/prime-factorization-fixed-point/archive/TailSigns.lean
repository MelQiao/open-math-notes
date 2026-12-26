import TailFourth

/-! # At most one nontrivial small square root of one at each decimal width -/

namespace DecimalFixedPoint.Progression

variable {K J z U V : ℕ}

private theorem prime_sides {p a b : ℕ} (hp : p.Prime) (h : ¬(p ∣ a ∧ p ∣ b))
    (hd : p^z ∣ a*b) : p^z ∣ a ∨ p^z ∣ b := by
  by_cases h₁ : p ∣ b
  · exact .inr (((hp.coprime_iff_not_dvd.mpr fun h₂ => h ⟨h₂,h₁⟩).pow_left z).dvd_of_dvd_mul_left hd)
  exact .inl (((hp.coprime_iff_not_dvd.mpr h₁).pow_left z).dvd_of_dvd_mul_right hd)

private theorem signs (hk : 1 < K) (hr : 1 ≡ K^2 [MOD 10*10^z]) :
    (2^z ∣ K-1 ∨ 2^z ∣ K+1) ∧ (5^(z+1) ∣ K-1 ∨ 5^(z+1) ∣ K+1) := by
  have hd := (Nat.modEq_iff_dvd' (by nlinarith : 1 ≤ K^2)).mp hr
  rw [show K^2-1 = (K-1)*(K+1) by
    rw [Nat.sub_mul,one_mul, mul_add,mul_one,sq]
    omega, mul_comm 10, ← pow_succ, show 10 = 2*5 by rfl, mul_pow] at hd
  have ht := (dvd_mul_right (2^(z+1)) (5^(z+1))).trans hd
  have hf := (dvd_mul_left (5^(z+1)) (2^(z+1))).trans hd
  refine ⟨?_,prime_sides (by decide : Nat.Prime 5) (by omega) hf⟩
  have h₁ : 2 ∣ K-1 := by
    have h₂ := Nat.prime_two.dvd_mul.mp ((dvd_pow_self 2 (by omega : z+1 ≠ 0)).trans ht)
    omega
  obtain ⟨u,hu⟩ := h₁
  have hu' : K+1 = 2*(u+1) := by omega
  by_cases hu₂ : 2 ∣ u
  · have h₃ := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ u+1)).pow_left z
    left
    apply h₃.dvd_of_dvd_mul_right
    rw [pow_succ,hu',show (K-1)*(2*(u+1)) = (K-1)*(u+1)*2 by ring] at ht
    exact (mul_dvd_mul_iff_right (by decide : (2:ℕ) ≠ 0)).mp ht
  have h₃ := (Nat.prime_two.coprime_iff_not_dvd.mpr hu₂).pow_left z
  right
  apply h₃.dvd_of_dvd_mul_left
  rw [pow_succ,hu,show 2*u*(K+1) = u*(K+1)*2 by ring] at ht
  exact (mul_dvd_mul_iff_right (by decide : (2:ℕ) ≠ 0)).mp ht

private theorem opposite (hco : U.Coprime V) (hk : 1 < K) (hs : 2*K < U*V)
    (hu : U ∣ K-1 ∨ U ∣ K+1) (hv : V ∣ K-1 ∨ V ∣ K+1) :
    (U ∣ K-1 ∧ V ∣ K+1) ∨ (U ∣ K+1 ∧ V ∣ K-1) := by
  rcases hu with h | h <;> rcases hv with g | g
  · have := Nat.le_of_dvd (by omega) (hco.mul_dvd_of_dvd_of_dvd h g)
    omega
  · exact .inl ⟨h,g⟩
  · exact .inr ⟨h,g⟩
  have := Nat.le_of_dvd (by omega) (hco.mul_dvd_of_dvd_of_dvd h g)
  omega

private theorem same (hco : U.Coprime V) (hk : 1 < K) (hj : 1 < J)
    (hs : 2*K < U*V) (ht : 2*J < U*V)
    (ha : U ∣ K-1 ∧ V ∣ K+1) (hb : U ∣ J-1 ∧ V ∣ J+1) : K = J := by
  have h₁ : K-1 ≡ J-1 [MOD U] := (Nat.modEq_zero_iff_dvd.mpr ha.1).trans
    (Nat.modEq_zero_iff_dvd.mpr hb.1).symm
  have h₂ : K+1 ≡ J+1 [MOD V] := (Nat.modEq_zero_iff_dvd.mpr ha.2).trans
    (Nat.modEq_zero_iff_dvd.mpr hb.2).symm
  have h₃ := h₁.add_right 2
  rw [show K-1+2 = K+1 by omega,show J-1+2 = J+1 by omega] at h₃
  have h₄ := (Nat.modEq_and_modEq_iff_modEq_mul hco).mp ⟨h₃,h₂⟩
  have := h₄.eq_of_lt_of_lt (by omega) (by omega)
  omega

private theorem diff (hco : U.Coprime V) (hk : 1 < K) (hj : 1 < J)
    (hs : 2*K < U*V) (ht : 2*J < U*V)
    (ha : U ∣ K-1 ∧ V ∣ K+1) (hb : U ∣ J+1 ∧ V ∣ J-1) : False := by
  have h₁ := dvd_add ha.1 hb.1
  have h₂ := dvd_add ha.2 hb.2
  rw [show K-1+(J+1) = K+J by omega] at h₁
  rw [show K+1+(J-1) = K+J by omega] at h₂
  have := Nat.le_of_dvd (by omega) (hco.mul_dvd_of_dvd_of_dvd h₁ h₂)
  omega

theorem unique_small_root (hk : 1 < K) (hj : 1 < J)
    (hs : 4*K < 10*10^z) (ht : 4*J < 10*10^z)
    (hr : 1 ≡ K^2 [MOD 10*10^z]) (hr' : 1 ≡ J^2 [MOD 10*10^z]) : K = J := by
  have hco := ((by decide : Nat.Coprime 2 5).pow_left z).pow_right (z+1)
  have hw : 10*10^z = 2*(2^z*5^(z+1)) := by
    rw [show 10 = 2*5 by rfl,mul_pow,pow_succ]
    ring
  rw [hw] at hs ht
  have h₁ : 2*K < 2^z*5^(z+1) := by omega
  have h₂ : 2*J < 2^z*5^(z+1) := by omega
  obtain ⟨a,b⟩ := signs hk hr
  obtain ⟨c,d⟩ := signs hj hr'
  rcases opposite hco hk h₁ a b with A|A <;> rcases opposite hco hj h₂ c d with B|B
  · exact same hco hk hj h₁ h₂ A B
  · exact (diff hco hk hj h₁ h₂ A B).elim
  · exact (diff hco hj hk h₂ h₁ B A).elim
  exact same hco.symm hk hj (by rwa [mul_comm (5^_)]) (by rwa [mul_comm (5^_)]) A.symm B.symm

end DecimalFixedPoint.Progression
