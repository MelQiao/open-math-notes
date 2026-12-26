import Bounds

/-!
# A reciprocal inequality and a size bound in terms of total multiplicity

Normalize each weighted sum by its leading term. The relative increment
and the relative decrement bound the same simple reciprocal on both sides.
-/

open Finset

namespace OeisA245211

private lemma more_than_one {n : ℕ} (hn : 0 < n) (h : a n = n) :
    1 < n.primeFactors.card := by
  have hf := fixed_product hn.ne' h
  by_contra! h'
  rcases eq_or_lt_of_le h' with h1|h0
  · obtain ⟨p,he⟩ := card_eq_one.mp h1
    have hm : p ∈ n.primeFactors := by rw [he]; simp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hm
    rw [he,prod_singleton] at hf
    have hv : p ∣ H (n.factorization p) p := hf.symm ▸ dvd_mul_of_dvd_right hd _
    unfold H at hv
    rw [sum_range_succ'] at hv
    have hd' : p ∣ ∑ i ∈ range (n.factorization p), (i+1+1) * p^(i+1) := by
      apply dvd_sum
      intro i _
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero i)) _
    have := (Nat.dvd_add_right hd').mp hv
    exact hp.not_dvd_one (by simpa using this)
  · rw [card_eq_zero.mp (by omega : n.primeFactors.card = 0),prod_empty] at hf
    have hd : 0 < n.divisors.card := card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hn.ne'⟩
    nlinarith

private noncomputable def ratio (e p : ℕ) : ℝ := (H e p : ℝ)/(((e : ℝ)+1)*p^e)
private noncomputable def lead (e p : ℕ) : ℝ := (e : ℝ)/(((e : ℝ)+1)*p)

private lemma rise {e p : ℕ} (he : 0 < e) (hp : 0 < p) :
    0 < lead e p ∧ lead e p ≤ ratio e p - 1 ∧ 1 - (ratio e p)⁻¹ < lead e p := by
  have ht : 0 < H e p := by
    exact sum_pos (fun j _ => by positivity) ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  have hstep : H e p = H (e-1) p + (e+1)*p^e := by
    unfold H
    rw [sum_range_succ, Nat.sub_add_cancel he]
  have hlow : e * p^e ≤ p * H (e-1) p := by
    have hi : (e-1+1)*p^(e-1) ≤ H (e-1) p :=
      single_le_sum (f:= fun j => (j+1)*p^j) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.lt_succ_self _))
    rw [Nat.sub_add_cancel he] at hi
    calc
      _ = p * (e*p^(e-1)) := by rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel he]
      _ ≤ _ := Nat.mul_le_mul_left _ hi
  have hhigh : (e+1)*p*H (e-1) p < e*H e p := by
    unfold H
    rw [Nat.sub_add_cancel he, sum_range_succ',mul_add, mul_sum, mul_sum]
    have hle : (∑ j ∈ range e, (e+1)*p*((j+1)*p^j)) ≤
        ∑ j ∈ range e, e*((j+1+1)*p^(j+1)) := by
      refine sum_le_sum fun j hj => ?_
      have := mem_range.mp hj
      have h' : (e+1)*(j+1) ≤ e*(j+1+1) := by nlinarith
      rw [pow_succ']
      nlinarith only [Nat.mul_le_mul_right (p*p^j) h']
    exact hle.trans_lt (Nat.lt_add_of_pos_right (by simpa using he))
  have hlo : (e : ℝ)*p^e ≤ p*(H (e-1) p : ℝ) := by exact_mod_cast hlow
  have hhi : ((e : ℝ)+1)*p*(H (e-1) p : ℝ) < e*(H e p : ℝ) := by exact_mod_cast hhigh
  have hr : (H e p : ℝ) = (H (e-1) p : ℝ)+((e : ℝ)+1)*p^e := by exact_mod_cast hstep
  unfold lead ratio
  refine ⟨by positivity, ?_, ?_⟩
  · field_simp
    nlinarith only [hlo,congrArg (fun x : ℝ => x*p) hr]
  · rw [inv_div]
    field_simp
    nlinarith only [hhi,congrArg (fun x : ℝ => x*((e : ℝ)+1)*p) hr]

private lemma bracket {s : Finset ℕ} {u v : ℕ → ℝ}
    (h : ∀ p ∈ s, 0 < u p ∧ u p ≤ v p - 1 ∧ 1 - (v p)⁻¹ < u p)
    (hs : s.Nonempty) :
    1 - (∏ p ∈ s, v p)⁻¹ < ∑ p ∈ s, u p ∧
      (∑ p ∈ s, u p) ≤ (∏ p ∈ s, v p) - 1 ∧
      (1 < s.card → (∑ p ∈ s, u p) < (∏ p ∈ s, v p) - 1) := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert x s hx ih =>
    obtain ⟨h1,h2,h3⟩ := h x (mem_insert_self ..)
    rw [prod_insert hx, sum_insert hx, card_insert_of_notMem hx]
    rcases s.eq_empty_or_nonempty with h0|hne
    · subst s
      simpa using (show 1 - (v x)⁻¹ < u x ∧ u x ≤ v x - 1 from ⟨h3,h2⟩)
    have h' := fun p hp => h p (mem_insert_of_mem hp)
    obtain ⟨hl,hu,_⟩ := ih h' hne
    have hs' : 0 < ∑ p ∈ s, u p := sum_pos (fun p hp => (h' p hp).1) hne
    have ht : 1 < ∏ p ∈ s, v p := by linarith
    have hh : 1 < v x := by linarith
    have ha := mul_pos (sub_pos.mpr hh) (sub_pos.mpr ht)
    have hb := mul_nonneg
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ hh.le))
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht.le))
    rw [mul_inv_rev]
    refine ⟨by nlinarith only [hb,h3,hl],?_,?_⟩
    · nlinarith only [ha,h2,hu]
    · intro _
      nlinarith only [ha,h2,hu]

/-- The weighted sum of prime reciprocals lies strictly between 1/(D+1)
and 1/D, where D is the divisor count. -/
theorem reciprocal_window {n : ℕ} (hn : 0 < n) (h : a n = n) :
    let D : ℝ := n.divisors.card
    let U := ∑ p ∈ n.primeFactors,
      (n.factorization p : ℝ) / (((n.factorization p : ℝ) + 1) * p)
    1 < (D+1)*U ∧ D*U < 1 := by
  let D : ℝ := n.divisors.card
  let u (p : ℕ) := lead (n.factorization p) p
  let v (p : ℕ) := ratio (n.factorization p) p
  have hs := more_than_one hn h
  have hc : 0 < n.divisors.card := card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hn.ne'⟩
  have hD : 0 < D := by unfold D; exact_mod_cast hc
  have h' (p) (hp : p ∈ n.primeFactors) :
      0 < u p ∧ u p ≤ v p - 1 ∧ 1 - (v p)⁻¹ < u p := by
    have hp' := Nat.prime_of_mem_primeFactors hp
    exact rise (hp'.factorization_pos_of_dvd hn.ne' (Nat.mem_primeFactors.mp hp).2.1) hp'.pos
  have hv : (∏ p ∈ n.primeFactors, v p) = (D+1)/D := by
    have hf : (∏ p ∈ n.primeFactors, (H (n.factorization p) p : ℝ)) = (D+1)*n := by
      unfold D
      exact_mod_cast fixed_product hn.ne' h
    have hw : (∏ p ∈ n.primeFactors, ((n.factorization p : ℝ)+1)) = D := by
      unfold D
      exact_mod_cast (Nat.card_divisors hn.ne').symm
    have hn' : (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = n := by
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.ne').symm
    unfold v ratio
    rw [prod_div_distrib, prod_mul_distrib, hf,hw,hn',mul_div_mul_right _ _ (by positivity)]
  obtain ⟨hl,_,hu⟩ := bracket h' (card_pos.mp (by omega))
  specialize hu hs
  rw [hv,inv_div,← div_self (show D+1 ≠ 0 by positivity)] at hl
  rw [hv] at hu
  change 1 < (D+1)*(∑ p ∈ n.primeFactors, u p) ∧ D*(∑ p ∈ n.primeFactors, u p) < 1
  constructor
  · field_simp at hl
    linarith
  · field_simp at hu
    linarith

-- Weighted arithmetic-geometric mean, in the form needed for an
-- integer lower bound. The weights need not be normalized.
private lemma weighted {s : Finset ℕ} {e : ℕ → ℕ} {v : ℕ → ℝ}
    (hv : ∀ p ∈ s, 0 < v p)
    (h : (∑ p ∈ s, (e p : ℝ) * v p) < ∑ p ∈ s, (e p : ℝ)) :
    (∏ p ∈ s, v p ^ e p) < 1 := by
  have hp := fun p h' => pow_pos (hv p h') (e p)
  apply (Real.log_neg_iff (prod_pos hp)).mp
  rw [Real.log_prod (fun p h' => (hp p h').ne')]
  calc
    _ ≤ ∑ p ∈ s, ((e p : ℝ)*v p - (e p : ℝ)) := by
      refine sum_le_sum fun p h' => ?_
      rw [Real.log_pow]
      have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hv p h'))
        (Nat.cast_nonneg (α := ℝ) (e p))
      simpa only [mul_sub,mul_one] using this
    _ < 0 := by rw [sum_sub_distrib]; exact sub_neg.mpr h

/-- With S prime factors counted with multiplicity, the product of the
individual base bounds can be strengthened by a weighted mean inequality. -/
theorem mass_bound {n : ℕ} (hn : 0 < n) (h : a n = n) :
    let S := ∑ p ∈ n.primeFactors, n.factorization p
    (S*n.divisors.card)^S <
      (∏ p ∈ n.primeFactors, (n.factorization p + 1)^n.factorization p) * n := by
  let D := n.divisors.card
  let e (p : ℕ) := n.factorization p
  let S := ∑ p ∈ n.primeFactors, e p
  let v (p : ℕ) := ((S : ℝ)*D)/(((e p : ℝ)+1)*p)
  have hD : 0 < D := card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hn.ne'⟩
  have hS : 0 < S := by
    have hs := more_than_one hn h
    exact sum_pos (fun _ hp =>
      (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.ne'
        (Nat.mem_primeFactors.mp hp).2.1) (card_pos.mp (by omega))
  have hv (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < v p := by
    have := (Nat.prime_of_mem_primeFactors hp).pos
    unfold v
    positivity
  have h' : (∑ p ∈ n.primeFactors, (e p : ℝ)*v p) < ∑ p ∈ n.primeFactors, (e p : ℝ) := by
    calc
      _ = (S : ℝ) * ((D : ℝ) * ∑ p ∈ n.primeFactors, (e p : ℝ)/(((e p : ℝ)+1)*p)) := by
        rw [mul_sum,mul_sum]
        refine sum_congr rfl (fun p _ => ?_)
        unfold v
        ring
      _ < (S : ℝ)*1 := mul_lt_mul_of_pos_left (reciprocal_window hn h).2 (by positivity)
      _ = _ := by rw [mul_one]; unfold S; push_cast; rfl
  have ht := weighted hv h'
  unfold v at ht
  simp only [div_pow,mul_pow,prod_div_distrib,prod_mul_distrib,prod_pow_eq_pow_sum] at ht
  have hn' : (∏ p ∈ n.primeFactors, (p : ℝ)^e p) = n := by
    unfold e
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  rw [hn'] at ht
  have hd : 0 < (∏ p ∈ n.primeFactors, ((e p : ℝ)+1)^e p) * n :=
    mul_pos (prod_pos fun _ _ => by positivity) (by positivity)
  rw [div_lt_one hd, ← mul_pow] at ht
  change (S*D)^S < (∏ p ∈ n.primeFactors, (e p+1)^e p)*n
  exact_mod_cast ht

end OeisA245211
