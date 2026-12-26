import Triple

/-!
# Bounds for a repeated last prime in the three-prime case

The two remaining singleton positions give linear equations. We give
a local derivation so the argument needs no extra problem axioms.
-/

namespace DecimalFixedPoint
open OeisA67599

theorem append_power {m q w : ℕ} (hm : 2 ≤ m) (hq : q.Prime) (hw : 1 ≤ w)
    (hmax : ∀ p ∈ m.primeFactors, p < q) :
    a (m*q^w) = (a m * shift q + q)*shift w+w := by
  have hn := hm.trans (Nat.le_mul_of_pos_right m (pow_pos hq.pos w))
  have hl (p : ℕ) (hp : p ∈ m.primeFactorsList) : p < q :=
    hmax p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp)
  have hs : (m*q^w).primeFactorsList = m.primeFactorsList ++ List.replicate w q := by
    have h := Nat.perm_primeFactorsList_mul (by omega : m ≠ 0) (pow_ne_zero w hq.ne_zero)
    rw [hq.primeFactorsList_pow] at h
    apply h.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm)
      (Nat.primeFactorsList_sorted _).pairwise
    rw [List.pairwise_append]
    refine ⟨(Nat.primeFactorsList_sorted m).pairwise,by simp [List.pairwise_replicate],?_⟩
    intro p hp z hz
    rw [(List.mem_replicate.mp hz).2]
    exact (hl p hp).le
  have hd : List.Disjoint m.primeFactorsList (List.replicate w q) := by
    intro p hp h
    exact (hl p hp).ne (List.mem_replicate.mp h).2
  have hq' : q ∉ m.primeFactorsList := fun h => lt_irrefl q (hl q h)
  have he : m.primeFactorsList.count q = 0 := List.count_eq_zero_of_not_mem hq'
  have hmap : m.primeFactorsList.dedup.flatMap
      (fun p => [p,(m.primeFactorsList ++ List.replicate w q).count p])
      = m.primeFactorsList.dedup.flatMap (fun p => [p,m.primeFactorsList.count p]) := by
    apply List.flatMap_congr
    intro p hp
    have h := (hl p (List.mem_dedup.mp hp)).ne
    simp [List.count_append,List.count_replicate,h.symm]
  simp only [a,if_neg (not_lt.mpr hm),if_neg (not_lt.mpr hn),hs,hd.dedup_append,
    List.replicate_dedup (by omega : w ≠ 0),List.flatMap_append,hmap]
  rw [Nat.primeFactorsList_count_eq] at he
  simp [List.count_append,List.count_replicate,he,concatenateNats,shift]

namespace ThreeEnd

variable {p r q u v w : ℕ}

def code (p u r v q w : ℕ) :=
  ((((p*shift u+u)*shift r+r)*shift v+v)*shift q+q)*shift w+w

theorem equation (hp : p.Prime) (hr : r.Prime) (hq : q.Prime) (hl : p < r) (ht : r < q)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) :
    a (p^u*r^v*q^w) = code p u r v q w := by
  have hm : 2 ≤ p^u*r^v :=
    (hp.two_le.trans (Nat.le_self_pow (by omega : u ≠ 0) p)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hr.pos _))
  have hmax (z : ℕ) (hz : z ∈ (p^u*r^v).primeFactors) : z < q := by
    have h := Nat.prime_of_mem_primeFactors hz
    rcases h.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hz) with he | he
    · have := (Nat.prime_dvd_prime_iff_eq h hp).mp (h.dvd_of_dvd_pow he)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq h hr).mp (h.dvd_of_dvd_pow he)
      omega
  rw [append_power hm hq hw hmax,encode_pair hp hr hl hu hv]
  rfl

theorem square (hp : p.Prime) (hr : r.Prime) (hq : q.Prime) (hl : p < r) (ht : r < q)
    (hu : 1 ≤ u) (he : code p u r v q 2 = p^u*r^v*q^2) :
    p = 2 ∧ 2 ≤ u := by
  have hp' := hp.two_le
  have hr2 : ¬ 2 ∣ r^v := fun hd => by
    have := hr.eq_one_or_self_of_dvd _ (Nat.prime_two.dvd_of_dvd_pow hd)
    omega
  have hq2 : ¬ 2 ∣ q^2 := fun hd => by
    have := hq.eq_one_or_self_of_dvd _ (Nat.prime_two.dvd_of_dvd_pow hd)
    omega
  have hodd := hq.eq_two_or_odd.resolve_left (by omega)
  have h4 : 4 ∣ p^u*r^v*q^2 := by
    obtain ⟨y,hy⟩ := dvd_mul_of_dvd_right (Tail.shift_dvd hq.pos)
      (((p*shift u+u)*shift r+r)*shift v+v)
    rw [← he,code,hy,shift_digit (by decide : 0 < 2) (by decide)]
    omega
  have h₂ : 2 ∣ p^u*r^v*q^2 := dvd_trans (by decide : 2 ∣ 4) h4
  have h : 2 ∣ p^u :=
    (Nat.prime_two.dvd_mul.mp ((Nat.prime_two.dvd_mul.mp h₂).resolve_right hq2)).resolve_right hr2
  have hpeq : p = 2 := by
    have := hp.eq_one_or_self_of_dvd _ (Nat.prime_two.dvd_of_dvd_pow h)
    omega
  refine ⟨hpeq,?_⟩
  by_contra! hsmall
  rw [show u = 1 by omega,hpeq,pow_one,mul_assoc] at h4
  have h' : 2 ∣ r^v*q^2 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h4
  exact hr2 ((Nat.prime_two.dvd_mul.mp h').resolve_right hq2)

theorem mass (hp : 2 ≤ p) (hr : 3 ≤ r) (hq : 5 ≤ q)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w)
    (he : code p u r v q w = p^u*r^v*q^w) :
    p^(u-1)*r^(v-1)*q^(w-1) ≤ 200*shift u*shift v*shift w := by
  have step (x y : ℕ) : x*shift y+y+1 ≤ (x+1)*shift y := by
    rw [Nat.succ_mul]
    have := lt_shift y
    omega
  have ha := (step p u).trans (Nat.mul_le_mul_right _ (show p+1 ≤ 2*p by omega))
  have hb := (step _ r).trans (Nat.mul_le_mul ha (shift_le (by omega : 0 < r)))
  have hc := (step _ v).trans (Nat.mul_le_mul_right _ hb)
  have hd := (step _ q).trans (Nat.mul_le_mul hc (shift_le (by omega : 0 < q)))
  have hf := (step _ w).trans (Nat.mul_le_mul_right _ hd)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p*r*q by positivity)
  calc
    _ = p^(u-1)*p*(r^(v-1)*r)*(q^(w-1)*q) := by ring
    _ = p^u*r^v*q^w := by
      rw [← pow_succ,← pow_succ,← pow_succ,Nat.sub_add_cancel hu,Nat.sub_add_cancel hv,
        Nat.sub_add_cancel hw]
    _ = code p u r v q w := he.symm
    _ ≤ 2*p*shift u*(10*r)*shift v*(10*q)*shift w := (Nat.le_succ _).trans hf
    _ = _ := by ring

private theorem ordinary {x e : ℕ} (hx : 2 ≤ x) (he : 1 ≤ e) : shift e ≤ 10*x^(e-1) := by
  have h := Nat.lt_two_pow_self (n := e-1)
  exact (shift_le he).trans (Nat.mul_le_mul_left _
    ((show e ≤ 2^(e-1) by omega).trans (Nat.pow_le_pow_left hx _)))

private theorem cap {x e : ℕ} (hx : 2 ≤ x) (he : 1 ≤ e) (h : x^(e-1) ≤ 20000*shift e) :
    x^(e-1) ≤ 2000000 := by
  have hsmall : e < 100 := by
    by_contra! hbig
    have step : 20000*(10*e) < 2^(e-1) := by
      clear h he
      induction e,hbig using Nat.le_induction with
      | base => decide
      | succ e he ih =>
        rw [show e+1-1=e-1+1 by omega,pow_succ]
        omega
    exact step.not_ge ((Nat.pow_le_pow_left hx _).trans
      (h.trans (Nat.mul_le_mul_left _ (shift_le he))))
  exact h.trans (Nat.mul_le_mul_left _ (shift_le_hundred hsmall))

theorem bounds (hp : 2 ≤ p) (hr : 3 ≤ r) (hq : 5 ≤ q)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 2 ≤ w)
    (h : p^(u-1)*r^(v-1)*q^(w-1) ≤ 200*shift u*shift v*shift w) :
    u ≤ 21 ∧ v ≤ 14 ∧ w ≤ 10 ∧ (3 ≤ w → q ≤ 447) ∧ (2 ≤ u → p*q ≤ 200000) := by
  have hr' : 2 ≤ r := by omega
  have hq' : 2 ≤ q := by omega
  have hw' : 1 ≤ w := by omega
  have hu' := ordinary hp hu
  have hv' := ordinary hr' hv
  have hw'' := ordinary hq' hw'
  have ub := cap hp hu (by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < r^(v-1)*q^(w-1) by positivity)
    rw [← mul_assoc]
    exact h.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left _ hv') hw'').trans (by ring_nf; exact le_rfl)))
  have vb := cap hr' hv (by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < p^(u-1)*q^(w-1) by positivity)
    rw [← mul_assoc,mul_comm (r^(v-1))]
    exact h.trans ((Nat.mul_le_mul (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ hu')) hw'').trans (by ring_nf; exact le_rfl)))
  have wb := cap hq' hw' (by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < p^(u-1)*r^(v-1) by positivity)
    rw [mul_comm (q^(w-1))]
    exact h.trans ((Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hu') hv')).trans (by ring_nf; exact le_rfl)))
  refine ⟨?_,?_,?_,?_,?_⟩
  · by_contra! hx
    have := (Nat.pow_le_pow_left hp 21).trans
      (Nat.pow_le_pow_right (by omega) (show 21 ≤ u-1 by omega))
    omega
  · by_contra! hx
    have := (Nat.pow_le_pow_left hr 14).trans
      (Nat.pow_le_pow_right (by omega) (show 14 ≤ v-1 by omega))
    omega
  · by_contra! hx
    have := (Nat.pow_le_pow_left hq 10).trans
      (Nat.pow_le_pow_right (by omega) (show 10 ≤ w-1 by omega))
    omega
  · intro hw3
    have hq2 : q^2 ≤ 200000 := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < p^(u-1)*r^(v-1)*q^(w-3) by positivity)
      calc
        _ = p^(u-1)*r^(v-1)*(q^(w-3)*q^2) := by ring
        _ = p^(u-1)*r^(v-1)*q^(w-1) := by rw [← pow_add,show w-3+2=w-1 by omega]
        _ ≤ _ := h.trans ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hu') hv')
          (Weight.exp_cover (.inr rfl) hq' hw3)).trans (by ring_nf; exact le_rfl))
    by_contra! hx
    exact (Nat.not_lt_of_le hq2) (lt_of_lt_of_le (by decide : 200000 < 448^2)
      (Nat.pow_le_pow_left hx 2))
  · intro hu2
    apply Nat.le_of_mul_le_mul_right _ (show 0 < p^(u-2)*r^(v-1)*q^(w-2) by positivity)
    calc
      _ = p^(u-2)*p*r^(v-1)*(q^(w-2)*q) := by ring
      _ = p^(u-1)*r^(v-1)*q^(w-1) := by
        rw [← pow_succ,← pow_succ,show u-2+1=u-1 by omega,show w-2+1=w-1 by omega]
      _ ≤ _ := h.trans ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (Weight.exp_cover (.inl rfl) hp hu2)) hv') (Weight.exp_cover (.inl rfl) hq' hw)).trans
          (by ring_nf; exact le_rfl))

end ThreeEnd
end DecimalFixedPoint
