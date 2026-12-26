import SharedConic

/-! # An exact affine relation between reciprocal shortened prefixes -/

namespace DecimalFixedPoint.Shared

open OeisA67599

variable {M N P A C E r s v q R S U Y i j k z w T B D : ℕ}

private theorem mod_pair (h : Collision M P A E r v q R U Y i z T)
    (hR : D ∣ R) (hU : D ∣ U) : M*i*q+M*v ≡ P*v [MOD D] := by
  obtain ⟨_,hy,_,_,hx,ha,_⟩ := h
  have h₁ : M*r ≡ P*v [MOD D] := by
    have hg : D ∣ 10*i*Y := dvd_mul_of_dvd_right
      (dvd_trans hR (by rw [hy]; exact dvd_mul_left R z)) _
    rw [hx]
    simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr hg).add_left (P*v)
  have h₂ : r ≡ v+i*q [MOD D] := by
    have h₃ := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hR A)).add_right r
    have h₄ := ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hU E)).add_right v).add_right (i*q)
    rw [ha,zero_add] at h₃
    rw [zero_add] at h₄
    exact h₃.symm.trans h₄
  rw [mul_assoc,add_comm,← mul_add]
  exact (h₂.symm.mul_left M).trans h₁

private theorem eliminate (hx : M*i*q+M*v ≡ P*v [MOD D])
    (hy : N*j*q+N*v ≡ P*v [MOD D]) (hi : i = j+k) (hv : D.Coprime v) :
    N*P*j+M*N*k ≡ M*P*i [MOD D] := by
  apply Nat.ModEq.cancel_right_of_coprime hv
  calc
    _ = N*j*(P*v)+M*N*k*v := by ring
    _ ≡ N*j*(M*i*q+M*v)+M*N*k*v [MOD D] :=
      (hx.symm.mul_left (N*j)).add_right _
    _ = M*i*(N*j*q+N*v) := by rw [hi];ring
    _ ≡ M*i*(P*v) [MOD D] := hy.mul_left (M*i)
    _ = _ := by ring

/-- With m₁ = m₃ + 10iY and m₂ = m₃ + 10jY, the reciprocals of
M, N, P are affine functions of i, j, 0. The equality avoids division. -/
theorem reciprocal_line (hx : Collision M P A E r v q R U Y i z T)
    (hy : Collision N P C E s v q S U Y j w T)
    (hR : D ∣ R) (hS : D ∣ S) (hU : D ∣ U) (hv : D.Coprime v)
    (hi : i = j+k) (hM : M ≤ B) (hN : N ≤ B) (hP : P ≤ B) (hB : B^2*i < D) :
    N*P*j+M*N*k = M*P*i := by
  have h := eliminate (mod_pair hx hR hU) (mod_pair hy hS hU) hi hv
  apply h.eq_of_lt_of_lt
  · apply lt_of_le_of_lt _ hB
    rw [hi,sq,mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul hN hP))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul hM hN))
  · rw [sq] at hB
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul hM hP)) hB

/-- An equivalent symmetric identity in the three penultimate primes. -/
def Aligned (M N P r s v : ℕ) : Prop :=
  M^2*N*r + N^2*P*s + P^2*M*v = M^2*P*r + N^2*M*s + P^2*N*v

theorem aligned (hx : M*r = P*v+10*i*Y) (hy : N*s = P*v+10*j*Y)
    (hi : i = j+k) (he : N*P*j+M*N*k = M*P*i) : Aligned M N P r s v := by
  unfold Aligned
  rw [hi] at hx he
  linear_combination M*N*hx - M*P*hx + N*P*hy - N*M*hy + 10*Y*he

end DecimalFixedPoint.Shared
