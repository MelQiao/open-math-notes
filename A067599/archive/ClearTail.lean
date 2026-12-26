import ClearSize

/-! # Split off the largest prime and identify the short cofactor -/

namespace DecimalFixedPoint.Clear

open OeisA67599 Progression

variable {m n q b D L K G R : ℕ}

def threshold (s L : ℕ) := 384+64*s+(16*s^2+1)*L

theorem single_tail (hn : 2 ≤ n) (ha : a n = n) (hL : 1 ≤ L) (hb : b < 10^L)
    (hs : threshold (few n 2) L ≤ D+1) (hd : 10^D ≤ b*n) :
    ∃ m q, n = m*q ∧ 2 ≤ m ∧ Nat.Prime q ∧ ∀ p ∈ m.primeFactors, p < q := by
  obtain ⟨q,hq,hl⟩ := Finset.exists_max_image n.primeFactors id
    (Nat.nonempty_primeFactors.mpr hn)
  have hpr := Nat.prime_of_mem_primeFactors hq
  have h₀ : n ≠ 0 := by omega
  have hlast : n.factorization q < 2 := by
    by_contra! he
    have hh := repeated_last_lt hn ha hq hl he
    have hh' := Nat.mul_lt_mul_of_lt_of_le hb hh.le (by positivity)
    rw [←pow_add] at hh'
    have hh'' := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp (hd.trans_lt hh')
    unfold threshold at hs
    nlinarith only [hs,hh'',Nat.zero_le (few n 2),
      Nat.mul_le_mul_left ((few n 2)^2) hL, Nat.zero_le ((few n 2)^2)]
  obtain ⟨m,hmul⟩ := Nat.dvd_of_mem_primeFactors hq
  rw [mul_comm] at hmul
  have hm : 2 ≤ m := by
    by_contra! h
    interval_cases m
    · simp at hmul
      omega
    · simp at hmul
      exact fixed_not_prime ha (hmul.symm ▸ hpr)
  refine ⟨m,q,hmul,hm,hpr,?_⟩
  intro p hp
  have hm' : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,by
      rw [hmul]
      exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) _,h₀⟩
  apply lt_of_le_of_ne (hl p hm')
  rintro rfl
  have hd' : p^2 ∣ n := by
    rw [hmul,sq]
    exact Nat.mul_dvd_mul (Nat.dvd_of_mem_primeFactors hp) (dvd_refl _)
  exact hlast.not_ge ((hpr.pow_dvd_iff_le_factorization h₀).mp hd')

theorem head_bound (hm : 2 ≤ m) (hq : q.Prime) (hmax : ∀ p ∈ m.primeFactors, p < q)
    (ha : a (m*q) = m*q) (hL : 1 ≤ L) (hs : threshold (few (m*q) 2) L ≤ D)
    (hw : ∀ p ∈ m.primeFactors, let k := (Nat.digits 10 p).length
      k*k ≤ (6*L+1)*k+4*L*D) :
    ∃ R, m < 10^R ∧ 2*(R+L)+2 ≤ D := by
  have hn := Nat.mul_ne_zero (by omega : m ≠ 0) hq.ne_zero
  have ht : 0 < few (m*q) 2 := by
    have he' : ¬q ∣ m := fun h => (lt_irrefl q) (hmax q (Nat.mem_primeFactors.mpr ⟨hq,h,by omega⟩))
    apply Finset.card_pos.mpr
    refine ⟨q,Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,dvd_mul_left _ _,by omega⟩,?_⟩⟩
    rw [Nat.factorization_mul (by omega : m ≠ 0) hq.ne_zero,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd he',hq.factorization_self]
    decide
  obtain ⟨t,ht'⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  unfold threshold at hs
  rw [ht',Nat.succ_eq_add_one] at hs
  exact short_head hm hq hmax ha hL hw ht' (by nlinarith only [hs,hL])

theorem identify (hm : 2 ≤ m) (hq : q.Prime) (hmax : ∀ p ∈ m.primeFactors, p < q)
    (ha : a (m*q) = m*q) (hb : 0 < b) (hb' : b < 10^L) (hg : G < 10^L)
    (he : b*(m*q) = K*10^D+G) (hd : 10^D ≤ b*(m*q))
    (hr : m < 10^R) (hr' : 2*(R+L) ≤ D) :
    b < G ∧ (m-10)*G = b*m ∧ m-10 ∣ b := by
  have eq := (last_prime_iff hm hq hmax).mp ha
  have h₀ := (prefix_range hq eq).1
  have h₁ : b*m < 10^(R+L) := by
    rw [pow_add,mul_comm b]
    exact Nat.mul_lt_mul_of_lt_of_le hr hb'.le (by positivity)
  have h₂ : (m-10)*G < 10^(R+L) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le (by omega : m-10 < 10^R) hg.le (by positivity)
  have ht : 10^(R+L) ≤ q := by
    by_contra! hh
    have hx := Nat.pow_le_pow_right (by decide : 0 < 10) hr'
    rw [two_mul,pow_add] at hx
    have := Nat.mul_lt_mul_of_lt_of_le h₁ hh.le (by positivity)
    rw [mul_assoc] at this
    exact (hx.trans hd).not_gt this
  have h₃ : 10^(R+L) ∣ shift q :=
    Nat.pow_dvd_pow 10 ((Nat.lt_digits_length_iff (b:=10) (by decide) q).mpr ht).le
  have hd₁ : (m-10)*K*10^D ≡ 0 [MOD 10^(R+L)] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 10 (by omega)) _)
  have hd₂ : b*m*(10*a m)*shift q ≡ 0 [MOD 10^(R+L)] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h₃ _)
  have hc : (m-10)*K*10^D+(m-10)*G = b*m*(10*a m)*shift q+b*m := by
    linear_combination b*m*eq - (m-10)*he
  have hx := hd₁.add_right ((m-10)*G)
  have hy := hd₂.add_right (b*m)
  rw [hc,zero_add] at hx
  rw [zero_add] at hy
  have hh := (hx.symm.trans hy).eq_of_lt_of_lt h₂ h₁
  refine ⟨?_,hh,?_⟩
  · by_contra! h
    have ht' := Nat.mul_le_mul_left (m-10) h
    nlinarith only [ht',hh,Nat.sub_add_cancel (show 10 ≤ m by omega),hb,
      congrArg (fun x => b*x) (Nat.sub_add_cancel (show 10 ≤ m by omega))]
  have hf : fits m (Nat.digits 10 q).length := ⟨q,eq.symm⟩
  have hcop : (m-10).Coprime m := by
    have h := Nat.coprime_self_add_right.mpr (coprime hf).symm
    rwa [Nat.sub_add_cancel (by omega : 10 ≤ m)] at h
  exact hcop.dvd_of_dvd_mul_right (show m-10 ∣ b*m from ⟨G,hh.symm⟩)

end DecimalFixedPoint.Clear
