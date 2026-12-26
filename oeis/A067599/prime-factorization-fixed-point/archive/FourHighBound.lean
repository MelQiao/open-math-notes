import FourLow

/-!
# Digit and exponent bounds for the high-exponent case

A four-prime solution of at least 16 digits ending in q^w with w ≥ 3
has 101 ≤ q ≤ 4472 and w = 3 or 4. Every exponent is one digit.
-/

namespace DecimalFixedPoint.Four

variable {p r s q u v z w : ℕ}

private theorem drop {x e : ℕ} (hx : 2 ≤ x) (he : 1 ≤ e) :
    shift e ≤ 10*x^(e-1) := by
  have := Nat.lt_two_pow_self (n := e-1)
  exact (shift_le he).trans (Nat.mul_le_mul_left _
    ((show e ≤ 2^(e-1) by omega).trans (Nat.pow_le_pow_left hx _)))

private theorem short {x e : ℕ} (hx : 3 ≤ x) (he : e ≤ 28) (hq : 101 ≤ q)
    (hb : x^(e-1)*q^2 ≤ 2000000*shift e) : e < 10 := by
  by_contra! hbig
  have ht := (Nat.pow_le_pow_left hx 9).trans
    (Nat.pow_le_pow_right (by omega : 0 < x) (by omega : 9 ≤ e-1))
  have := (Nat.mul_le_mul ht (Nat.pow_le_pow_left hq 2)).trans hb
  have := shift_le_hundred (by omega : e < 100)
  omega

variable (h : Case p r s q u v z w)
include h

private theorem Case.total :
    p^u*r^v*s^z*q^w < shift p*shift r*shift s*shift q*(shift u*shift v*shift z*shift w) := by
  have hf : p*shift u+u+1 ≤ shift p*shift u := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ (show p+1 ≤ shift p from lt_shift p))
    rw [Nat.succ_mul]
    have := lt_shift u
    omega
  refine h.upper.trans_le ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ hf)))))).trans ?_)
  ring_nf
  exact le_rfl

theorem Case.lower (hn : 10^15 ≤ p^u*r^v*s^z*q^w) (ho : HasOnce u v z w) :
    101 ≤ q := by
  by_contra! ht
  have := h.pr
  have := h.rs
  have := h.sq
  have := h.ge.2.2.2
  have := h.hq.eq_two_or_odd
  have hh := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (shift_le_hundred (by omega : p < 100)) (shift_le_hundred (by omega : r < 100)))
    (shift_le_hundred (by omega : s < 100))) (shift_le_hundred (by omega : q < 100))
  obtain ⟨⟨h1,_⟩,⟨h2,_⟩,⟨h3,_⟩,⟨h4,_⟩⟩ := h.caps
  have h₁ := shift_le_hundred (by omega : u < 100)
  have h₂ := shift_le_hundred (by omega : v < 100)
  have h₃ := shift_le_hundred (by omega : z < 100)
  have h₄ := shift_le_hundred (by omega : w < 100)
  have he : shift u*shift v*shift z*shift w ≤ 10000000 := by
    have ha : shift 1 ≤ 10 := le_of_eq (shift_digit (by decide) (by decide))
    rcases ho with rfl | rfl | rfl | rfl
    · exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha h₂) h₃) h₄
    · exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ ha) h₃) h₄
    · exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) ha) h₄
    · exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃) ha
  exact (h.total.trans_le (Nat.mul_le_mul hh he)).not_ge hn

private theorem Case.tail (hq : 101 ≤ q) :
    (w ≤ 4 ∧ q^(w-1) ≤ 20000000) ∧ p^(u-1)*q^(w-1) ≤ 2000000*shift u := by
  have hw : w < 10 := by
    by_contra! h'
    have ht := (Nat.pow_le_pow_left hq 9).trans
      (Nat.pow_le_pow_right h.hq.pos (by omega : 9 ≤ w-1))
    have := h.caps.2.2.2.2
    omega
  have hu := drop h.hp.two_le h.hu
  have hv := drop h.hr.two_le h.hv
  have hz := drop h.hs.two_le h.hz
  have hr := h.hr.pos
  have hs := h.hs.pos
  have hp := h.hp.pos
  have hm := h.mass
  rw [shift_digit (by have := h.hw;omega : 0 < w) hw] at hm
  have hb : p^(u-1)*q^(w-1) ≤ 2000000*shift u := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < r^(v-1)*s^(z-1) by positivity)
    rw [show p^(u-1)*q^(w-1)*(r^(v-1)*s^(z-1)) =
      p^(u-1)*r^(v-1)*s^(z-1)*q^(w-1) by ring]
    exact hm.trans ((Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hv) hz)).trans (by ring_nf;exact le_rfl))
  have ht : q^(w-1) ≤ 20000000 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < p^(u-1) by positivity)
    exact hb.trans ((Nat.mul_le_mul_left _ hu).trans (by ring_nf;exact le_rfl))
  refine ⟨⟨?_,ht⟩,hb⟩
  by_contra! h'
  have := (Nat.pow_le_pow_left hq 4).trans
    (Nat.pow_le_pow_right h.hq.pos (by omega : 4 ≤ w-1))
  omega

theorem Case.single_digits (hw : 3 ≤ w) (hq : 101 ≤ q) :
    u < 10 ∧ v < 10 ∧ z < 10 ∧ (w = 3 ∨ w = 4) ∧ q^w ≤ 20000000*q := by
  obtain ⟨hp,hr,hs,_⟩ := h.ge
  obtain ⟨_,hu,hv,hz⟩ := h.high hw
  obtain ⟨⟨hw4,ht⟩,hb⟩ := h.tail hq
  refine ⟨?_,short hr h.caps.2.1.1 hq hv,short (by omega) h.caps.2.2.1.1 hq hz,
    by omega,?_⟩
  · by_cases he : p = 2
    · have hw' : w = 4 := by
        by_contra! hn
        have h2 : 2 ∣ p^u := by
          rw [he]
          exact dvd_pow (dvd_refl _) (Nat.ne_of_gt h.hu)
        have hd : 2 ∣ p^u*r^v*s^z*q^w :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left h2 _) _) _
        rw [h.eqn,show w=3 by omega,shift_digit (by decide : 0 < 3) (by decide)] at hd
        omega
      by_contra! h'
      have ha := (Nat.pow_le_pow_left hp 9).trans
        (Nat.pow_le_pow_right h.hp.pos (by omega : 9 ≤ u-1))
      rw [hw'] at hb
      have := (Nat.mul_le_mul ha (Nat.pow_le_pow_left hq 3)).trans hb
      have := shift_le_hundred (by have := h.caps.1.1;omega : u < 100)
      omega
    exact short (by omega) h.caps.1.1 hq hu
  · have hh := Nat.mul_le_mul_right q ht
    rw [← pow_succ,Nat.sub_add_cancel (by omega)] at hh
    exact hh

theorem Case.third_once (hn : 10^15 ≤ p^u*r^v*s^z*q^w)
    (hw : 3 ≤ w) (hq : 1000 ≤ q) : z = 1 := by
  obtain ⟨hu,hv,hz,hw',_⟩ := h.single_digits hw (by omega)
  obtain ⟨hq2,_,_,hs⟩ := h.high hw
  have hq4 : q < 10^4 := by
    by_contra! hbig
    have := Nat.pow_le_pow_left hbig 2
    omega
  have hq' : shift q ≤ 10000 := Nat.pow_le_pow_right (by decide)
    ((Nat.digits_length_le_iff (b := 10) (k := 4) (by decide) q).mpr hq4)
  by_contra! hne
  have hz' := h.hz
  have ht := Nat.le_self_pow (by omega : z-1 ≠ 0) s
  rw [shift_digit hz' hz] at hs
  have := (Nat.mul_le_mul ht (Nat.pow_le_pow_left hq 2)).trans hs
  have := h.pr
  have := h.rs
  have hh := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (shift_le_hundred (by omega : p < 100)) (shift_le_hundred (by omega : r < 100)))
    (shift_le_hundred (by omega : s < 100))) hq'
  have htot := h.total
  rw [shift_digit h.hu hu,shift_digit h.hv hv,shift_digit h.hz hz,
    shift_digit (by omega : 0 < w) (by omega)] at htot
  have := htot.trans_le (Nat.mul_le_mul_right _ hh)
  omega

end DecimalFixedPoint.Four
