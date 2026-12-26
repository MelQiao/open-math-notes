import FourSideSound
import FourBase

/-! # The largest prime cannot have exponent two -/

namespace DecimalFixedPoint.Four

variable {p r s q u v z w : ℕ}

/-- In the application this condition follows from the theorem for powerful numbers. -/
def HasOnce (u v z w : ℕ) : Prop := u = 1 ∨ v = 1 ∨ z = 1 ∨ w = 1

theorem Case.first_two (h : Case p r s q u v z 2) : p = 2 ∧ 2 ≤ u := by
  obtain ⟨hp,hr,hs,hq⟩ := h.ge
  have odd {a k : ℕ} (ha : a.Prime) (ha' : 2 < a) : ¬ 2 ∣ a^k := fun hd => by
    have := ha.eq_one_or_self_of_dvd _ (Nat.prime_two.dvd_of_dvd_pow hd)
    omega
  have h4 : 4 ∣ p^u*r^v*s^z*q^2 := by
    obtain ⟨y,hy⟩ := dvd_mul_of_dvd_right (Tail.shift_dvd h.hq.pos)
      (ThreeEnd.code p u r v s z)
    have := h.hq.eq_two_or_odd.resolve_left (by omega)
    rw [h.eqn,hy,shift_digit (by decide : 0 < 2) (by decide)]
    omega
  have h₂ : 2 ∣ p^u*r^v*s^z*q^2 := dvd_trans (by decide : 2 ∣ 4) h4
  have h' : ¬2 ∣ r^v*s^z*q^2 := fun hd =>
    odd h.hr hr ((Nat.prime_two.dvd_mul.mp ((Nat.prime_two.dvd_mul.mp hd).resolve_right
      (odd h.hq (by omega)))).resolve_right (odd h.hs (by omega)))
  rw [mul_assoc (p^u) (r^v) (s^z),mul_assoc (p^u)] at h₂ h4
  have he := (Nat.prime_two.dvd_mul.mp h₂).resolve_right h'
  have hp2 : p = 2 := by
    have := h.hp.eq_one_or_self_of_dvd _ (Nat.prime_two.dvd_of_dvd_pow he)
    omega
  refine ⟨hp2,?_⟩
  by_contra! hsmall
  have := h.hu
  rw [show u=1 by omega,hp2,pow_one] at h4
  exact h' (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h4)

private theorem double (hc : squareJobs.accept = true) (h : Case 2 r s q u 1 1 2)
    (hu : 2 ≤ u) : False := by
  obtain ⟨_,hr,_,hq⟩ := h.ge
  apply exclude_square hc h.hr h.hs h.hq hr h.rs h.sq hq hu (by have := h.caps.1.1;omega)
  · have he := h.eqn
    simp only [ThreeEnd.code,shift_digit (by decide : 0 < 1) (by decide),
      shift_digit (by decide : 0 < 2) (by decide),pow_one] at he
    rw [show 2^u*(q*q)*r*s=2^u*r*s*q^2 by ring,he,middle,front]
    ring
  have hb := h.upper
  simp only [shift_digit (by decide : 0 < 1) (by decide),
    shift_digit (by decide : 0 < 2) (by decide),pow_one] at hb
  apply Nat.lt_of_mul_lt_mul_right (a := r*s)
  rw [show 2^u*(q*q)*(r*s)=2^u*r*s*q^2 by ring]
  refine hb.trans_le ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (shift_le h.hr.pos))) (shift_le h.hs.pos))))).trans ?_)
  rw [front]
  ring_nf
  exact le_rfl

private theorem left (hc : sideJobs.accept = true) (h : Case 2 r s q u v 1 2)
    (hu : 2 ≤ u) (hv : 2 ≤ v) : False := by
  obtain ⟨_,hr,_,hq⟩ := h.ge
  apply exclude_side hc h.hr h.hq hr (h.rs.trans h.sq) hq hu h.caps.1.1 hv h.caps.2.1.1
  · have hb := h.upper
    simp only [shift_digit (by decide : 0 < 1) (by decide),
      shift_digit (by decide : 0 < 2) (by decide),pow_one] at hb
    apply Nat.lt_of_mul_lt_mul_right (a := s)
    rw [show 2^u*r^v*(q*q)*s=2^u*r^v*s*q^2 by ring]
    refine hb.trans_le ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (shift_le h.hs.pos))))).trans ?_)
    rw [front]
    ring_nf
    exact le_rfl
  intro hq'
  apply first_side h.hr h.hs h.rs h.sq hq'
  have he := h.eqn
  simp only [ThreeEnd.code,shift_digit (by decide : 0 < 1) (by decide),
    shift_digit (by decide : 0 < 2) (by decide),pow_one] at he
  rw [show 2^u*r^v*(q*q)*s=2^u*r^v*s*q^2 by ring,he,front]
  ring

private theorem right (hc : sideJobs.accept = true) (h : Case 2 r s q u 1 z 2)
    (hu : 2 ≤ u) (hz : 2 ≤ z) : False := by
  obtain ⟨_,_,hs,hq⟩ := h.ge
  apply exclude_side hc h.hs h.hq (by omega) h.sq hq hu h.caps.1.1 hz h.caps.2.2.1.1
  · have hb := h.upper
    simp only [shift_digit (by decide : 0 < 1) (by decide),
      shift_digit (by decide : 0 < 2) (by decide),pow_one] at hb
    apply Nat.lt_of_mul_lt_mul_right (a := r)
    rw [show 2^u*s^z*(q*q)*r=2^u*r*s^z*q^2 by ring]
    refine hb.trans_le ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (shift_le h.hr.pos))))))).trans ?_)
    rw [front]
    ring_nf
    exact le_rfl
  intro hq'
  apply last_side h.hr h.rs h.sq hq'
  have he := h.eqn
  simp only [ThreeEnd.code,shift_digit (by decide : 0 < 1) (by decide),
    shift_digit (by decide : 0 < 2) (by decide),pow_one] at he
  rw [show 2^u*s^z*(q*q)*r=2^u*r*s^z*q^2 by ring,he,front]
  ring

theorem exclude_two (hc : squareJobs.accept = true) (hd : sideJobs.accept = true)
    (h : Case p r s q u v z 2) (ho : HasOnce u v z 2) : False := by
  obtain ⟨rfl,hu⟩ := h.first_two
  have hv := h.hv
  have hz := h.hz
  unfold HasOnce at ho
  by_cases h1 : z = 1
  · subst z
    by_cases h2 : v = 1
    · subst v
      exact double hc h hu
    exact left hd h hu (by omega)
  rw [show v=1 by omega] at h
  exact right hd h hu (by omega)

end DecimalFixedPoint.Four
