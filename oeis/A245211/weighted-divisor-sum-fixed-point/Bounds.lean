import FormalConjectures.OEIS.«245211»

/-!
# Bounds for any positive fixed point of OEIS A245211

We use the weighted geometric sum identity from the work of Liu and Stone.
At each prime, we can first use just the leading term, then a lower rational
approximation, and finally the exact value. A positive rational gap determines
which factor we can improve while controlling the growth of the denominator.
The original uniqueness conjecture is not assumed here.
-/

open Finset

namespace OeisA245211

/-- The sum of the weighted divisors of a prime power, including the power itself. -/
def H (e p : ℕ) : ℕ := ∑ j ∈ range (e + 1), (j + 1) * p ^ j

open ArithmeticFunction in
theorem fixed_product {n : ℕ} (hn : n ≠ 0) (h : a n = n) :
    (∏ p ∈ n.primeFactors, H (n.factorization p) p) = (n.divisors.card + 1) * n := by
  have hm := (isMultiplicative_id.pmul (isMultiplicative_sigma (k := 0))).mul isMultiplicative_zeta
  calc
    _ = (ArithmeticFunction.id.pmul (sigma 0) * zeta) n := by
      rw [hm.multiplicative_factorization _ hn]
      refine prod_congr n.support_factorization.symm fun p hp => ?_
      have hprime := Nat.prime_of_mem_primeFactors hp
      dsimp only
      rw [H, mul_zeta_apply, Nat.sum_divisors_prime_pow hprime]
      refine sum_congr rfl fun j _ => ?_
      rw [pmul_apply, id_apply, sigma_zero_apply_prime_pow hprime, mul_comm]
    _ = n * n.divisors.card + a n := by
      rw [mul_zeta_apply, ← Nat.cons_self_properDivisors hn, sum_cons]
      simp only [pmul_apply, id_apply, sigma_zero_apply, Nat.cons_self_properDivisors hn, a]
    _ = _ := by rw [h, add_mul, one_mul, mul_comm n]

theorem H_formula (e p : ℕ) :
    (p - 1 : ℤ) ^ 2 * (H e p : ℤ) =
      (((e : ℤ) + 1) * p ^ 2 - ((e : ℤ) + 2) * p) * (p : ℤ) ^ e + 1 := by
  induction e with
  | zero =>
    simp [H]
    ring
  | succ e ih =>
    have h : H (e + 1) p = H e p + (e + 1 + 1) * p ^ (e + 1) := sum_range_succ _ _
    rw [h, Nat.cast_add, mul_add, ih]
    push_cast
    ring

theorem large_factor {n p : ℕ} (h : a n = n) (hp : p ∈ n.primeFactors) :
    n.divisors.card < 2 * p := by
  obtain ⟨hprime, ⟨m, rfl⟩, hn⟩ := Nat.mem_primeFactors.mp hp
  have hm : m ≠ 0 := right_ne_zero_of_mul hn
  have hlt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm) hprime.one_lt
  have hc : m.divisors.card < p := by
    by_cases hm1 : m = 1
    · exact (Nat.card_divisors_le_self m).trans_lt (hm1 ▸ hprime.one_lt)
    apply Nat.lt_of_mul_lt_mul_right (a := m)
    rw [mul_comm _ m, ← h, a]
    have hm' := Nat.mem_properDivisors.mpr ⟨Nat.dvd_mul_left m p, hlt⟩
    have h1 := Nat.one_mem_properDivisors_iff_one_lt.mpr (show 1 < p * m by omega)
    exact single_lt_sum (f := fun d : ℕ => d * d.divisors.card) (Ne.symm hm1) hm' h1
      (by simp) (fun _ _ _ => Nat.zero_le _)
  have hsub : (p * m).divisors ⊆ m.divisors ∪ m.divisors.image (p * ·) := by
    intro d hd
    have hdvd := (Nat.mem_divisors.mp hd).1
    by_cases hpd : p ∣ d
    · obtain ⟨k, rfl⟩ := hpd
      have hk := (Nat.mul_dvd_mul_iff_left hprime.pos).mp hdvd
      exact mem_union_right _ (mem_image.mpr ⟨k, Nat.mem_divisors.mpr ⟨hk, hm⟩, rfl⟩)
    · have hdm := (hprime.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hdvd
      exact mem_union_left _ (Nat.mem_divisors.mpr ⟨hdm, hm⟩)
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ m.divisors.card + m.divisors.card := Nat.add_le_add_left card_image_le _
    _ < 2 * p := by omega

-- A sum of relative error bounds, cleared of denominators.
private lemma defect {s : Finset ℕ} {x y : ℕ → ℕ} {m : ℕ}
    (hle : ∀ i ∈ s, x i ≤ y i) (hy : ∀ i ∈ s, 0 < y i)
    (h : ∀ i ∈ s, m * (y i - x i) < y i) (hs : s.Nonempty) :
    m * ((∏ i ∈ s, y i) - ∏ i ∈ s, x i) < s.card * ∏ i ∈ s, y i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    have hle' (j) (hj : j ∈ s) := hle j (mem_insert_of_mem hj)
    have hy' (j) (hj : j ∈ s) := hy j (mem_insert_of_mem hj)
    have h' (j) (hj : j ∈ s) := h j (mem_insert_of_mem hj)
    have h₁ := Nat.mul_lt_mul_of_pos_right (h i (mem_insert_self ..)) (prod_pos hy')
    have h₂ : m * ((∏ j ∈ s, y j) - ∏ j ∈ s, x j) ≤ s.card * ∏ j ∈ s, y j := by
      rcases s.eq_empty_or_nonempty with h0|h0
      · simp [h0]
      exact (ih hle' hy' h' h0).le
    have h₃ := (Nat.mul_le_mul_left (x i) h₂).trans
      (Nat.mul_le_mul_right _ (hle i (mem_insert_self ..)))
    have h₄ : (∏ j ∈ s, x j) ≤ ∏ j ∈ s, y j := prod_le_prod' hle'
    have hxi := hle i (mem_insert_self ..)
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi]
    rw [Nat.mul_sub, Nat.sub_mul] at h₁
    rw [Nat.mul_sub, Nat.mul_sub] at h₃
    rw [Nat.mul_sub, Nat.sub_lt_iff_lt_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul hxi h₄))]
    have H₁ := (Nat.sub_lt_iff_lt_add
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hxi))).mp h₁
    have H₃ := Nat.le_add_of_sub_le h₃
    nlinarith only [H₁, H₃]

private lemma prior_terms (e p : ℕ) (hp : 2 ≤ p) (he : 0 < e) :
    (e+1)*p^e < H e p ∧ p * (H e p - (e+1)*p^e) ≤ H e p := by
  have h : H e p = H (e-1) p + (e+1)*p^e := by
    unfold H
    rw [sum_range_succ, Nat.sub_add_cancel he]
  have h0 : 0 < H (e-1) p := by
    unfold H
    exact sum_pos (fun i _ => by positivity) (nonempty_range_iff.mpr (by omega))
  refine ⟨by omega, ?_⟩
  rw [h, Nat.add_sub_cancel]
  rw [← h]
  unfold H
  rw [Nat.sub_add_cancel he, mul_sum, sum_range_succ']
  apply le_trans _ (Nat.le_add_right _ _)
  refine sum_le_sum fun i _ => ?_
  rw [pow_succ, mul_comm p, mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

private inductive Level
  | start
  | middle
  | final
  deriving DecidableEq

private def den (e p : ℕ) : Level → ℕ
  | .start => 1
  | .middle => (p-1)^2
  | .final => p^e

private def num (e p : ℕ) : Level → ℕ
  | .start => e+1
  | .middle => (e+1)*p^2 - (e+2)*p
  | .final => H e p

private def weight (e : ℕ) : Level → ℕ
  | .start => min (e+1) 6
  | .middle => 2
  | .final => 1

private lemma mid_eq (e p : ℕ) (hp : 2 ≤ p) :
    den e p .middle * H e p = num e p .middle * p^e + 1 := by
  have hle : (e+2)*p ≤ (e+1)*p^2 := by
    rw [pow_two, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  simp only [den, num]
  zify [hle, show 1 ≤ p by omega]
  exact H_formula e p

private lemma level_pos (e p : ℕ) (hp : 2 ≤ p) (he : 0 < e) (l : Level) :
    0 < den e p l ∧ 0 < weight e l := by
  cases l <;> simp only [den, weight]
  · omega
  · have : 0 < p-1 := by omega
    exact ⟨by positivity, by decide⟩
  · exact ⟨by positivity, by decide⟩

private lemma level_le (e p : ℕ) (hp : 2 ≤ p) (he : 0 < e) (l : Level) :
    num e p l * p^e ≤ den e p l * H e p ∧
    (l ≠ .final → num e p l * p^e < den e p l * H e p) := by
  cases l with
  | start =>
    simp only [num, den, one_mul]
    exact ⟨(prior_terms e p hp he).1.le, fun _ => (prior_terms e p hp he).1⟩
  | middle =>
    rw [mid_eq e p hp]
    omega
  | final => simp [num, den, mul_comm]

-- If the chosen factor has sufficiently large error, changing its denominator
-- raises the current budget to at most the b-th power, and divides its weight by b.
private lemma advance {e p m : ℕ} (hp : 2 ≤ p) (he : 0 < e) (l : Level)
    (h : den e p l * H e p ≤ m * (den e p l * H e p - num e p l * p^e)) :
    ∃ l' : Level, ∃ b : ℕ, 1 < b ∧ weight e l = b * weight e l' ∧
      m * den e p l' ≤ m^b * den e p l := by
  obtain ⟨h₀,h₁⟩ := prior_terms e p hp he
  have h₂ : p^e ≤ H e p := by
    have := Nat.mul_le_mul_right (p^e) (show 1 ≤ e+1 by omega)
    omega
  cases l with
  | start =>
    simp only [num, den, one_mul] at h
    have hpm : p ≤ m := (Nat.mul_le_mul_right_iff (show 0 < H e p - (e+1)*p^e by omega)).mp
      (h₁.trans h)
    by_cases hsmall : e+1 ≤ 6
    · refine ⟨.final, e+1, by omega, by simp [weight,hsmall], ?_⟩
      simp only [den, mul_one, pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpm _)
    · refine ⟨.middle, 3, by decide, by simp [weight, Nat.min_eq_right (by omega : 6 ≤ e+1)], ?_⟩
      simp only [den, mul_one]
      rw [show m^3 = m*m^2 by ring]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  | middle =>
    refine ⟨.final, 2, by decide, rfl, ?_⟩
    rw [mid_eq e p hp, Nat.add_sub_cancel_left, mul_one, ← mid_eq e p hp] at h
    have h₃ := (Nat.mul_le_mul_left _ h₂).trans h
    have hd : 1 ≤ den e p .middle := (level_pos e p hp he _).1
    have h₄ : p^e ≤ m := le_trans (Nat.le_mul_of_pos_left _ hd) h₃
    exact (Nat.mul_le_mul_left m h₄).trans (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hd)
  | final =>
    simp only [num, den, mul_comm (H e p), Nat.sub_self, mul_zero] at h
    have : 0 < p^e * H e p := Nat.mul_pos (by positivity) (by omega)
    omega

private lemma num_pos (e p : ℕ) (hp : 2 ≤ p) (he : 0 < e) (l : Level) :
    0 < num e p l := by
  cases l with
  | start => exact Nat.succ_pos _
  | middle =>
    simp only [num, pow_two, ← mul_assoc]
    exact Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_pos_right (by nlinarith) (by omega))
  | final => exact (prior_terms e p hp he).1.trans_le' (Nat.zero_le _)

-- A nonzero gap between the current product and the integer T is at least 1/Q.
-- Consequently some factor has relative error at least 1/(s.card * T * Q).
private lemma pick {s : Finset ℕ} {X Y : ℕ → ℕ} {T Q N : ℕ}
    (hY : (∏ i ∈ s, Y i) = T * Q * N)
    (hX : N ∣ ∏ i ∈ s, X i) (hN : 0 < N)
    (hx : ∀ i ∈ s, 0 < X i) (hl : ∀ i ∈ s, X i ≤ Y i)
    (h : ∃ i ∈ s, X i < Y i) :
    ∃ i ∈ s, Y i ≤ (s.card * T * Q) * (Y i - X i) := by
  by_contra! hbad
  obtain ⟨i,hi,hlt⟩ := h
  have h₁ := defect hl (fun j hj => (hx j hj).trans_le (hl j hj)) hbad ⟨i,hi⟩
  have h₂ := prod_lt_prod hx hl ⟨i,hi,hlt⟩
  obtain ⟨w,hw⟩ := hX
  rw [hY,hw,mul_comm N] at h₂
  have h₃ : N ≤ (∏ j ∈ s, Y j) - ∏ j ∈ s, X j := by
    rw [hY,hw,mul_comm N]
    have h₄ : w + 1 ≤ T * Q := (Nat.mul_lt_mul_right hN).mp h₂
    have := Nat.mul_le_mul_right N h₄
    rw [add_mul, one_mul] at this
    omega
  have := (Nat.mul_le_mul_left _ h₃).trans_lt h₁
  rw [hY] at this
  simp only [mul_assoc, lt_self_iff_false] at this

private lemma change_prod {s : Finset ℕ} {i : ℕ} (hi : i ∈ s)
    (F : ℕ → Level → ℕ) (u : ℕ → Level) (v : Level) :
    (∏ j ∈ s, F j (Function.update u i v j)) =
      F i v * ∏ j ∈ s.erase i, F j (u j) := by
  rw [← mul_prod_erase s _ hi, Function.update_self]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (mem_erase.mp hj).1]

private lemma bound_aux {s : Finset ℕ} {e : ℕ → ℕ} {T : ℕ}
    (hp : ∀ p ∈ s, 2 ≤ p) (he : ∀ p ∈ s, 0 < e p)
    (hf : (∏ p ∈ s, H (e p) p) = T * ∏ p ∈ s, p ^ e p) (u : ℕ → Level) :
    s.card * T * (∏ p ∈ s, p ^ e p) ≤
      (s.card * T * ∏ p ∈ s, den (e p) p (u p)) ^ (∏ p ∈ s, weight (e p) (u p)) := by
  let d (p : ℕ) := den (e p) p
  let w (p : ℕ) := weight (e p)
  let R (l : ℕ → Level) := ∏ p ∈ s, w p (l p)
  let Q (l : ℕ → Level) := ∏ p ∈ s, d p (l p)
  let B := s.card * T
  change B * _ ≤ (B * Q u) ^ R u
  suffices hall : ∀ z, ∀ l, R l = z → B * (∏ p ∈ s, p ^ e p) ≤ (B * Q l) ^ R l from
    hall _ u rfl
  intro z
  induction z using Nat.strong_induction_on with
  | h z ih =>
    intro l hz
    by_cases hdone : ∀ p ∈ s, l p = .final
    · have hr : R l = 1 := prod_eq_one fun p h => by simp [w, hdone p h, weight]
      have hq : Q l = ∏ p ∈ s, p ^ e p :=
        prod_congr rfl fun p h => by simp [d, hdone p h, den]
      rw [hr, pow_one, hq]
    push Not at hdone
    obtain ⟨i,hi,hri⟩ := hdone
    let X p := num (e p) p (l p) * p ^ e p
    let Y p := d p (l p) * H (e p) p
    have hY : (∏ p ∈ s, Y p) = T * Q l * ∏ p ∈ s, p ^ e p := by
      simp only [Y, prod_mul_distrib, hf, Q]
      ring
    have hX : (∏ p ∈ s, p ^ e p) ∣ ∏ p ∈ s, X p := by
      simp only [X, prod_mul_distrib]
      exact dvd_mul_left _ _
    have hx (p) (h : p ∈ s) : 0 < X p :=
      Nat.mul_pos (num_pos _ _ (hp p h) (he p h) _) (pow_pos (by have := hp p h; omega) _)
    have hxy (p) (h : p ∈ s) := level_le _ _ (hp p h) (he p h) (l p)
    obtain ⟨j,hj,hstep⟩ := pick hY hX
      (prod_pos (fun p h => pow_pos (by have := hp p h; omega) _)) hx
      (fun p h => (hxy p h).1) ⟨i,hi,(hxy i hi).2 hri⟩
    obtain ⟨v,b,hb,hw,hd⟩ := advance (hp j hj) (he j hj) (l j) hstep
    let l' := Function.update l j v
    have hr : R l = b * R l' := by
      unfold R l'
      rw [change_prod hj w, ← mul_prod_erase s (fun i => w i (l i)) hj, ← mul_assoc, ← hw]
    have hr0 : 0 < R l' :=
      prod_pos (fun p h => (level_pos _ _ (hp p h) (he p h) (l' p)).2)
    have hlt : R l' < z := by rw [← hz, hr]; exact lt_mul_of_one_lt_left hr0 hb
    have hq : B * Q l' ≤ (B * Q l)^b := by
      have hd0 : 0 < d j (l j) := (level_pos _ _ (hp j hj) (he j hj) _).1
      apply (Nat.mul_le_mul_right_iff hd0).mp
      apply le_trans _ hd
      change B * Q l' * d j (l j) ≤ B * Q l * d j v
      unfold Q l'
      rw [change_prod hj d, ← mul_prod_erase s (fun i => d i (l i)) hj]
      exact le_of_eq (by ring)
    rw [hr, pow_mul]
    exact (ih _ hlt l' rfl).trans (Nat.pow_le_pow_left hq _)

/-- The weight contributed by each prime is its divisor count capped at six. -/
def cost (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, min (n.factorization p + 1) 6

/-- A bound retaining the individual prime power weights. -/
theorem fixed_size {n : ℕ} (hn : 0 < n) (h : a n = n) :
    let B := n.primeFactors.card * (n.divisors.card + 1)
    B * n ≤ B ^ cost n := by
  have hp (p : ℕ) (hm : p ∈ n.primeFactors) := (Nat.prime_of_mem_primeFactors hm).two_le
  have he (p : ℕ) (hm : p ∈ n.primeFactors) : 0 < n.factorization p :=
    (Nat.prime_of_mem_primeFactors hm).factorization_pos_of_dvd hn.ne'
      (Nat.mem_primeFactors.mp hm).2.1
  have hf := fixed_product hn.ne' h
  conv_rhs at hf => rw [Nat.prod_primeFactors_pow_factorization hn.ne']
  have hb := bound_aux hp he hf (fun _ => .start)
  rw [← Nat.prod_primeFactors_pow_factorization hn.ne'] at hb
  simpa only [den, prod_const_one, mul_one, weight, cost] using hb

/-- Each exponent is at most three times the product of the weights. -/
theorem fixed_exponent {n p : ℕ} (h : a n = n) (hm : p ∈ n.primeFactors) :
    n.factorization p ≤ 3 * cost n := by
  obtain ⟨hprime,_,hn⟩ := Nat.mem_primeFactors.mp hm
  have hp := hprime.two_le
  let B := n.primeFactors.card * (n.divisors.card + 1)
  have hk0 : 0 < n.primeFactors.card := card_pos.mpr ⟨p,hm⟩
  have hB : 0 < B := Nat.mul_pos hk0 (Nat.succ_pos _)
  have hpow : p ^ n.factorization p ≤ n := by
    apply Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    exact dvd_prod_of_mem (fun q => q^n.factorization q) hm
  have hB' : B ≤ p^3 := by
    have hl := large_factor h hm
    have hc : n.primeFactors.card ≤ p := by
      have hb : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
        rw [Nat.card_divisors hn, ← prod_const]
        refine prod_le_prod' (fun q hq => ?_)
        have := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hn
          (Nat.mem_primeFactors.mp hq).2.1
        omega
      have hh : ∀ t : ℕ, 2*t ≤ 2^t := by
        intro t
        induction t with
        | zero => decide
        | succ t ih =>
          rw [pow_succ]
          by_cases h0 : t = 0
          · subst t; decide
          omega
      have := hh n.primeFactors.card
      omega
    refine (Nat.mul_le_mul hc (show n.divisors.card + 1 ≤ 2*p by omega)).trans ?_
    rw [show p^3 = p*(p*p) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp)
  apply (Nat.pow_le_pow_iff_right hprime.one_lt).mp
  rw [pow_mul]
  exact hpow.trans ((Nat.le_mul_of_pos_left _ hB).trans
    ((fixed_size (Nat.pos_of_ne_zero hn) h).trans (Nat.pow_le_pow_left hB' _)))

/-- A finite search bound expressed using only the number of distinct prime factors. -/
theorem support_bound {n : ℕ} (hn : 0 < n) (h : a n = n) :
    let k := n.primeFactors.card
    n ≤ (k * ((3 * 6^k + 1)^k + 1)) ^ (6^k) := by
  let k := n.primeFactors.card
  have hk : 0 < k := by
    by_contra! hc
    have hem : n.primeFactors = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
    have ht := Nat.prod_primeFactors_pow_factorization hn.ne'
    rw [hem, prod_empty] at ht
    rw [ht] at h
    exact (by decide : a 1 ≠ 1) h
  have hw : cost n ≤ 6 ^ k := by
    unfold k
    rw [← prod_const]
    exact prod_le_prod' fun _ _ => min_le_right _ _
  have hd : n.divisors.card ≤ (3 * 6 ^ k + 1)^k := by
    rw [Nat.card_divisors hn.ne']
    change _ ≤ _ ^ n.primeFactors.card
    rw [← prod_const]
    refine prod_le_prod' (fun p hp => Nat.add_le_add_right ?_ _)
    exact (fixed_exponent h hp).trans (Nat.mul_le_mul_left _ hw)
  have hb : 0 < k * (n.divisors.card + 1) := Nat.mul_pos hk (Nat.succ_pos _)
  exact (Nat.le_mul_of_pos_left n hb).trans ((fixed_size hn h).trans
    ((Nat.pow_le_pow_right hb hw).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left k (Nat.add_le_add_right hd 1)) _)))

end OeisA245211
