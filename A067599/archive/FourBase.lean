import TripleTail

/-! # Bounds for four prime powers in the decimal encoding -/

namespace DecimalFixedPoint.Four

open OeisA67599

variable {p r s q u v z w : ℕ}

structure Case (p r s q u v z w : ℕ) : Prop where
  hp : p.Prime
  hr : r.Prime
  hs : s.Prime
  hq : q.Prime
  pr : p < r
  rs : r < s
  sq : s < q
  hu : 1 ≤ u
  hv : 1 ≤ v
  hz : 1 ≤ z
  hw : 2 ≤ w
  eqn : p^u*r^v*s^z*q^w = (ThreeEnd.code p u r v s z*shift q+q)*shift w+w

theorem equation (hp : p.Prime) (hr : r.Prime) (hs : s.Prime) (hq : q.Prime)
    (pr : p < r) (rs : r < s) (sq : s < q)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hz : 1 ≤ z) (hw : 1 ≤ w) :
    a (p^u*r^v*s^z*q^w) = (ThreeEnd.code p u r v s z*shift q+q)*shift w+w := by
  have hm : 2 ≤ p^u*r^v*s^z :=
    ((hp.two_le.trans (Nat.le_self_pow (by omega : u ≠ 0) p)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hr.pos _))).trans
        (Nat.le_mul_of_pos_right _ (pow_pos hs.pos _))
  have hmax (b : ℕ) (hb : b ∈ (p^u*r^v*s^z).primeFactors) : b < q := by
    have h := Nat.prime_of_mem_primeFactors hb
    rcases h.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hb) with he | he
    · rcases h.dvd_mul.mp he with he | he
      · exact ((Nat.prime_dvd_prime_iff_eq h hp).mp (h.dvd_of_dvd_pow he)).trans_lt
          (pr.trans (rs.trans sq))
      · exact ((Nat.prime_dvd_prime_iff_eq h hr).mp (h.dvd_of_dvd_pow he)).trans_lt (rs.trans sq)
    · exact ((Nat.prime_dvd_prime_iff_eq h hs).mp (h.dvd_of_dvd_pow he)).trans_lt sq
  rw [append_power hm hq hw hmax,ThreeEnd.equation hp hr hs pr rs hu hv hz]

private theorem step (a b : ℕ) : a*shift b+b+1 ≤ (a+1)*shift b := by
  rw [Nat.succ_mul]
  have := lt_shift b
  omega

variable (h : Case p r s q u v z w)
include h

theorem Case.ge : 2 ≤ p ∧ 3 ≤ r ∧ 5 ≤ s ∧ 7 ≤ q := by
  have := h.hp.two_le
  have := h.pr
  have := h.rs
  have := h.sq
  have := h.hs.eq_two_or_odd
  have := h.hq.eq_two_or_odd
  omega

theorem Case.upper :
    p^u*r^v*s^z*q^w < (p*shift u+u+1)*shift r*shift v*shift s*shift z*shift q*shift w := by
  rw [h.eqn,ThreeEnd.code]
  have a := step (p*shift u+u) r
  have b := (step _ v).trans (Nat.mul_le_mul_right _ a)
  have c := (step _ s).trans (Nat.mul_le_mul_right _ b)
  have d := (step _ z).trans (Nat.mul_le_mul_right _ c)
  have e := (step _ q).trans (Nat.mul_le_mul_right _ d)
  exact (step _ w).trans (Nat.mul_le_mul_right _ e)

theorem Case.mass :
    p^(u-1)*r^(v-1)*s^(z-1)*q^(w-1) ≤ 2000*shift u*shift v*shift z*shift w := by
  have ha := (step p u).trans (Nat.mul_le_mul_right _
    (show p+1 ≤ 2*p by have := h.hp.two_le;omega))
  have hb := Nat.mul_le_mul ha (shift_le h.hr.pos)
  have hc := Nat.mul_le_mul (Nat.mul_le_mul_right (shift v) hb) (shift_le h.hs.pos)
  have hd := Nat.mul_le_mul (Nat.mul_le_mul_right (shift z) hc) (shift_le h.hq.pos)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos h.hp.pos h.hr.pos) h.hs.pos) h.hq.pos)
  calc
    _ = p^(u-1)*p*(r^(v-1)*r)*(s^(z-1)*s)*(q^(w-1)*q) := by ring
    _ = p^u*r^v*s^z*q^w := by
      rw [← pow_succ,← pow_succ,← pow_succ,← pow_succ,Nat.sub_add_cancel h.hu,
        Nat.sub_add_cancel h.hv,Nat.sub_add_cancel h.hz,Nat.sub_add_cancel (le_trans (by decide) h.hw)]
    _ ≤ _ := h.upper.le.trans (Nat.mul_le_mul_right (shift w) hd)
    _ = _ := by ring

omit h in
private theorem simple {x e : ℕ} (hx : 2 ≤ x) (he : 1 ≤ e) : shift e ≤ 10*x^(e-1) := by
  have h₀ := Nat.lt_two_pow_self (n := e-1)
  exact (shift_le he).trans (Nat.mul_le_mul_left _
    ((show e ≤ 2^(e-1) by omega).trans (Nat.pow_le_pow_left hx _)))

omit h in
private theorem cap {x e B C D y b c d : ℕ} (hx : 2 ≤ x) (he : 1 ≤ e)
    (hb : B ≤ 10*b) (hc : C ≤ 10*c) (hd : D ≤ 10*d) (hy : 0 < y)
    (hy' : y = b*c*d) (hm : x^(e-1)*y ≤ 2000*shift e*B*C*D) :
    e ≤ 28 ∧ x^(e-1) ≤ 200000000 := by
  have h₀ : x^(e-1) ≤ 2000000*shift e := by
    apply Nat.le_of_mul_le_mul_right _ hy
    refine hm.trans ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hb) hc) hd).trans ?_)
    rw [hy']
    ring_nf
    exact le_rfl
  have he' : e < 100 := by
    by_contra! hbig
    have ha : 2000000*(10*e) < 2^(e-1) := by
      clear he h₀ hm
      induction e,hbig using Nat.le_induction with
      | base => decide
      | succ e he ih =>
        rw [show e+1-1=e-1+1 by omega,pow_succ]
        omega
    exact ha.not_ge ((Nat.pow_le_pow_left hx _).trans
      (h₀.trans (Nat.mul_le_mul_left _ (shift_le he))))
  have hu := h₀.trans (Nat.mul_le_mul_left _ (shift_le_hundred he'))
  refine ⟨?_,hu⟩
  by_contra! hf
  have := (Nat.pow_le_pow_left hx 28).trans
    (Nat.pow_le_pow_right (by omega : 0 < x) (by omega : 28 ≤ e-1))
  omega

theorem Case.caps :
    (u ≤ 28 ∧ p^(u-1) ≤ 200000000) ∧ (v ≤ 28 ∧ r^(v-1) ≤ 200000000) ∧
    (z ≤ 28 ∧ s^(z-1) ≤ 200000000) ∧ (w ≤ 28 ∧ q^(w-1) ≤ 200000000) := by
  have hw1 : 1 ≤ w := le_trans (by decide) h.hw
  have hp := h.hp.two_le
  have hr := h.hr.two_le
  have hs := h.hs.two_le
  have hq := h.hq.two_le
  have a := simple hp h.hu
  have b := simple hr h.hv
  have c := simple hs h.hz
  have d := simple hq hw1
  refine ⟨cap hp h.hu b c d ?_ rfl ?_,cap hr h.hv a c d ?_ rfl ?_,
    cap hs h.hz a b d ?_ rfl ?_,cap hq hw1 a b c ?_ rfl ?_⟩ <;>
    first | positivity | (convert h.mass using 1 <;> ring)

omit h in
private theorem cost {x e : ℕ} (hx : 2 ≤ x) (he : 3 ≤ e) : x^2*shift e ≤ 10*x^(e-1) := by
  refine (Nat.mul_le_mul_left _ (Weight.exp_cover (.inr rfl) hx he)).trans ?_
  rw [show x^2*(10*x^(e-3))=10*(x^(e-3)*x^2) by ring,← pow_add,show e-3+2=e-1 by omega]

theorem Case.high (hw : 3 ≤ w) :
    q^2 ≤ 20000000 ∧ p^(u-1)*q^2 ≤ 2000000*shift u ∧
    r^(v-1)*q^2 ≤ 2000000*shift v ∧ s^(z-1)*q^2 ≤ 2000000*shift z := by
  have hp := h.hp.two_le
  have hr := h.hr.two_le
  have hs := h.hs.two_le
  have hq := h.hq.two_le
  have a := simple hp h.hu
  have b := simple hr h.hv
  have c := simple hs h.hz
  have d := cost hq hw
  have main :
      p^(u-1)*r^(v-1)*s^(z-1)*q^2 ≤ 20000*shift u*shift v*shift z := by
    apply Nat.le_of_mul_le_mul_right _ (shift_pos w)
    have ht := Nat.mul_le_mul_left (p^(u-1)*r^(v-1)*s^(z-1)) d
    rw [← mul_assoc,show p^(u-1)*r^(v-1)*s^(z-1)*(10*q^(w-1)) =
      10*(p^(u-1)*r^(v-1)*s^(z-1)*q^(w-1)) by ring] at ht
    exact ht.trans ((Nat.mul_le_mul_left 10 h.mass).trans (by ring_nf;exact le_rfl))
  refine ⟨?_,?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < p^(u-1)*r^(v-1)*s^(z-1) by positivity)
    exact main.trans ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 20000 a) b) c).trans
      (by ring_nf;exact le_rfl))
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < r^(v-1)*s^(z-1) by positivity)
    exact (le_of_eq (by ring :
      r^(v-1)*s^(z-1)*(p^(u-1)*q^2) = p^(u-1)*r^(v-1)*s^(z-1)*q^2)).trans
        (main.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left _ b) c).trans (by ring_nf;exact le_rfl)))
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < p^(u-1)*s^(z-1) by positivity)
    exact (le_of_eq (by ring :
      p^(u-1)*s^(z-1)*(r^(v-1)*q^2) = p^(u-1)*r^(v-1)*s^(z-1)*q^2)).trans
        (main.trans ((Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a)) c).trans
          (by ring_nf;exact le_rfl)))
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < p^(u-1)*r^(v-1) by positivity)
    exact (le_of_eq (by ring :
      p^(u-1)*r^(v-1)*(s^(z-1)*q^2) = p^(u-1)*r^(v-1)*s^(z-1)*q^2)).trans
        (main.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ a) b)).trans
          (by ring_nf;exact le_rfl)))

end DecimalFixedPoint.Four
