import SplitNear

/-! # Removing the factor of ten for odd differences of lengths -/

namespace DecimalFixedPoint.Affine

variable {M A z x y T i : ℕ}

private theorem divides_root (hz : z = 1 ∨ z = 10) (hs : z ∣ x+y) (hp : z ∣ x*y) :
    z ∣ x := by
  rcases hz with rfl|rfl
  · exact one_dvd _
  have h {p : ℕ} (h : p.Prime) (hd : p ∣ 10) : p ∣ x := by
    rcases h.dvd_mul.mp (hd.trans hp) with hx|hy
    · exact hx
    exact (Nat.dvd_add_iff_left hy).mpr (hd.trans hs)
  exact (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd
    (h Nat.prime_two (by decide)) (h (by decide) (by decide))

private theorem drop_parity (hg : Good M) (ha : 0 < A) (hl : 100*A < M)
    (hz : z = 1 ∨ z = 10) (ht : M^3 ≤ 10*T^2)
    (hc : M.Coprime T) (hs : x+y=z*T*(M+100)) (hp : x*y=z*M^2*A)
    (ho : y ≤ x) (hy : 0 < y) :
    ∃ c : ℕ, 0 < c ∧ c ≤ 100 ∧ Near M T c := by
  have hz0 : 0 < z := by omega
  have hs' : z ∣ x+y := by rw [hs]; exact ⟨_,mul_assoc _ _ _⟩
  have hp' : z ∣ x*y := by rw [hp]; exact ⟨_,mul_assoc _ _ _⟩
  obtain ⟨a,hx⟩ := divides_root hz hs' hp'
  obtain ⟨b,hb⟩ := (Nat.dvd_add_iff_right (show z ∣ x from ⟨a,hx⟩)).mpr hs'
  have h : z*(a*b)=M^2*A := by
    apply Nat.eq_of_mul_eq_mul_left hz0
    rw [hx,hb] at hp
    linear_combination hp
  have hzM : M.Coprime z := hg.unit_ten.of_dvd_right (by rcases hz with rfl|rfl <;> decide)
  have hd : z ∣ A := (hzM.symm.pow_right 2).dvd_of_dvd_mul_left ⟨_,h.symm⟩
  obtain ⟨D,hD⟩ := hd
  have hpos : 0 < D := Nat.pos_of_ne_zero (by intro e; simp [hD,e] at ha)
  have hle : D ≤ A := Nat.le_of_dvd ha ⟨z,hD.trans (mul_comm _ _)⟩
  apply split_near (x:=a) (y:=b) hg hpos (by omega) ht hc
  · apply Nat.eq_of_mul_eq_mul_left hz0
    rw [hx,hb] at hs
    linear_combination hs
  · apply Nat.eq_of_mul_eq_mul_left hz0
    rw [hD] at h
    linear_combination h
  · rw [hx,hb] at ho
    exact Nat.le_of_mul_le_mul_left ho hz0
  exact Nat.pos_of_ne_zero (by intro e; simp [hb,e] at hy)

theorem near_by_length (hg : Good M) (ha : 0 < A) (hl : 100*A < M)
    (ht : M^3 ≤ 10^i) (hx : 0 < x) (hy : 0 < y)
    (hs : x+y=10^(i%2)*10^(i/2)*(M+100)) (hp : x*y=10^(i%2)*M^2*A) :
    ∃ c : ℕ, 0 < c ∧ c ≤ 100 ∧ Near M (10^(i/2)) c := by
  have hz : 10^(i%2) = 1 ∨ 10^(i%2) = 10 := by
    rcases (show i%2=0 ∨ i%2=1 by omega) with h|h <;> simp [h]
  have ht' : M^3 ≤ 10*(10^(i/2))^2 := by
    rw [← pow_mul,← pow_succ']
    exact ht.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hc := hg.unit_ten.pow_right (i/2)
  rcases le_total y x with h|h
  · exact drop_parity hg ha hl hz ht' hc hs hp h hy
  rw [add_comm] at hs
  rw [mul_comm x] at hp
  exact drop_parity hg ha hl hz ht' hc hs hp h hx

end DecimalFixedPoint.Affine
