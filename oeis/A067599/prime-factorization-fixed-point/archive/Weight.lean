import FormalConjectures.OEIS.«67599»

/-!
# Bounding repeated prime factors of decimal fixed points

A bound in terms of the number of exponents smaller than k, for k = 2 or 3.
We use natural numbers throughout. In particular, the product comparisons
do not approximate logarithms or divide by decimal weights.
-/

namespace DecimalFixedPoint

open OeisA67599

/-- Decimal place value immediately to the left of the entire block. -/
def shift (t : ℕ) : ℕ := 10 ^ (Nat.digits 10 t).length

theorem shift_pos (t : ℕ) : 0 < shift t := by unfold shift; positivity

theorem lt_shift (t : ℕ) : t < shift t :=
  Nat.lt_base_pow_length_digits (by decide : 1 < 10)

theorem shift_le {t : ℕ} (ht : 0 < t) : shift t ≤ 10*t :=
  Nat.base_pow_length_digits_le _ _ (by decide) ht.ne'

theorem shift_digit {t : ℕ} (ht : 0 < t) (ht' : t < 10) : shift t = 10 := by
  have h₀ := (Nat.lt_digits_length_iff (b := 10) (k := 0) (by decide) t).mpr ht
  have h₁ := (Nat.digits_length_le_iff (b := 10) (k := 1) (by decide) t).mpr ht'
  unfold shift
  rw [show (Nat.digits 10 t).length = 1 by omega]
  rfl

theorem shift_le_hundred {t : ℕ} (ht : t < 100) : shift t ≤ 100 := by
  have h₁ := (Nat.digits_length_le_iff (b := 10) (k := 2) (by decide) t).mpr ht
  exact Nat.pow_le_pow_right (by decide : 0 < 10) h₁

def width (n p : ℕ) : ℕ := shift p * shift (n.factorization p)

theorem width_pos (n p : ℕ) : 0 < width n p :=
  Nat.mul_pos (shift_pos _) (shift_pos _)

theorem concat_lt (x y : ℕ) : concatenateNats x y < (x+1)*shift y := by
  change x * shift y + y < _
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_lt_add_left (lt_shift y) _

theorem blocks_lt (n : ℕ) (l : List ℕ) (a : ℕ) :
    (l.flatMap fun p => [p,n.factorization p]).foldl concatenateNats a <
      (a+1) * (l.map (width n)).prod := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.map_cons, List.prod_cons]
    refine (ih _).trans_le ?_
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    refine le_trans (concat_lt _ _) ?_
    rw [width, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (concat_lt _ _)

theorem fixed_size {n : ℕ} (hn : 2 ≤ n) (ha : a n = n) :
    (∏ p ∈ n.primeFactors, p ^ n.factorization p) < ∏ p ∈ n.primeFactors, width n p := by
  have h := blocks_lt n n.primeFactorsList.dedup 0
  simp only [a, if_neg (not_lt.mpr hn), Nat.primeFactorsList_count_eq] at ha
  rw [ha, zero_add, one_mul, ← List.prod_toFinset _ (List.nodup_dedup _)] at h
  have h' : n.primeFactorsList.dedup.toFinset = n.primeFactors := by
    ext p
    simp only [Nat.primeFactors, List.mem_toFinset, List.mem_dedup]
  rw [h'] at h
  rw [← Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)]
  exact h

theorem exponent_pos {n p : ℕ} (hn : 2 ≤ n) (hp : p ∈ n.primeFactors) :
    1 ≤ n.factorization p :=
  (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd (by omega)
    (Nat.dvd_of_mem_primeFactors hp)

/-- Number of distinct prime factors occurring fewer than k times. -/
def few (n k : ℕ) : ℕ :=
  (n.primeFactors.filter fun p => n.factorization p < k).card

namespace Weight

def small (k : ℕ) : Finset ℕ :=
  if k = 2 then {2,3,5,7,11,13,17,19,23,29,31} else {2,3}

def budget (k : ℕ) : ℕ := if k = 2 then 2500000 else 47

-- top / bot represents the largest possible saving from using p.
def top (k p : ℕ) := if p ∈ small k then 10 * shift p else 1

def bot (k p : ℕ) := if p ∈ small k then p^k else 1

variable {k p e n : ℕ}

theorem bot_pos (k p : ℕ) : 0 < bot k p := by
  unfold bot
  split
  · have : p ≠ 0 := by
      intro he
      subst p
      rename_i h
      unfold small at h
      split at h <;> simp at h
    positivity
  · decide

theorem saving (hk : k = 2 ∨ k = 3) (p : ℕ) : bot k p ≤ top k p := by
  unfold bot top
  by_cases h : p ∈ small k
  · rw [if_pos h, if_pos h]
    have hs : ∀ q ∈ small k, q^k ≤ 10*shift q := by
      rcases hk with rfl | rfl <;> decide +kernel
    exact hs p h
  · rw [if_neg h, if_neg h]

theorem leading (hk : k = 2 ∨ k = 3) (hp : p.Prime) :
    10*shift p * bot k p ≤ p^k * top k p := by
  unfold bot top
  by_cases h : p ∈ small k
  · rw [if_pos h, if_pos h, mul_comm]
  rw [if_neg h, if_neg h, mul_one, mul_one]
  by_cases h' : p < 100
  · have hs : ∀ q : Fin 100, q.val.Prime → q.val ∉ small k → 10*shift q.val ≤ q.val^k := by
      rcases hk with rfl | rfl <;> decide +kernel
    exact hs ⟨p,h'⟩ hp h
  · have h₁ := shift_le hp.pos
    have h₂ : p^2 ≤ p^k := Nat.pow_le_pow_right hp.pos (by omega)
    nlinarith

theorem allowance (hk : k = 2 ∨ k = 3) (s : Finset ℕ) :
    (∏ p ∈ s, top k p) ≤ budget k * (∏ p ∈ s, bot k p) := by
  let t := s ∩ small k
  have ht : t ⊆ small k := Finset.inter_subset_right
  have ht₁ : t ⊆ s := Finset.inter_subset_left
  have up : (∏ p ∈ t, top k p) = ∏ p ∈ s, top k p := by
    apply Finset.prod_subset ht₁
    intro p hp h
    simp [top, show p ∉ small k from fun h' => h (Finset.mem_inter.mpr ⟨hp,h'⟩)]
  have down : (∏ p ∈ t, bot k p) = ∏ p ∈ s, bot k p := by
    apply Finset.prod_subset ht₁
    intro p hp h
    simp [bot, show p ∉ small k from fun h' => h (Finset.mem_inter.mpr ⟨hp,h'⟩)]
  have h : (∏ p ∈ small k, top k p) ≤ budget k * ∏ p ∈ small k, bot k p := by
    rcases hk with rfl | rfl <;> decide +kernel
  rw [← up, ← down]
  rw [← Finset.prod_sdiff ht, ← Finset.prod_sdiff (f := bot k) ht] at h
  have le : (∏ p ∈ small k \ t, bot k p) ≤ ∏ p ∈ small k \ t, top k p :=
    Finset.prod_le_prod' (fun p _ => saving hk p)
  apply Nat.le_of_mul_le_mul_left _ (Finset.prod_pos (s := small k \ t) (fun p _ => bot_pos k p))
  rw [mul_left_comm _ (budget k)]
  exact le_trans (Nat.mul_le_mul_right _ le) h

theorem exp_cover (hk : k = 2 ∨ k = 3) (hp : 2 ≤ p) (he : k ≤ e) :
    shift e ≤ 10*p^(e-k) := by
  by_cases he' : e < 10
  · rw [shift_digit (by omega) he']
    exact Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  have hg : ∀ x : ℕ, 10 ≤ x → x ≤ 2^(x-3) := by
    intro x hx
    induction x, hx using Nat.le_induction with
    | base => decide
    | succ x hx ih =>
      rw [show x+1-3=x-3+1 by omega, pow_succ]
      omega
  exact (shift_le (by omega)).trans (Nat.mul_le_mul_left _ ((hg e (by omega)).trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : e-3 ≤ e-k)).trans
    (Nat.pow_le_pow_left hp _))))

theorem frequent (hk : k = 2 ∨ k = 3) (hp : p.Prime) (he : k ≤ e) :
    shift p * shift e * bot k p ≤ p^e * top k p := by
  calc
    _ ≤ shift p * (10*p^(e-k)) * bot k p := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (exp_cover hk hp.two_le he))
    _ = p^(e-k) * (10*shift p * bot k p) := by ac_rfl
    _ ≤ p^(e-k) * (p^k * top k p) := Nat.mul_le_mul_left _ (leading hk hp)
    _ = _ := by rw [← mul_assoc, Nat.pow_sub_mul_pow _ he]

theorem per_factor (hk : k = 2 ∨ k = 3) (hn : 2 ≤ n) (hp : p ∈ n.primeFactors) :
    width n p * bot k p ≤
      p^(n.factorization p) * top k p * (if n.factorization p < k then 100 else 1) := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have he := exponent_pos hn hp
  unfold width
  split
  · rw [shift_digit he (by omega)]
    have h₁ := shift_le hpr.pos
    have h₂ := Nat.le_self_pow (by omega : n.factorization p ≠ 0) p
    calc
      _ ≤ 10*p^(n.factorization p)*10*top k p := Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (h₁.trans (Nat.mul_le_mul_left _ h₂))) (saving hk p)
      _ = _ := by ring
  · rw [mul_one]
    exact frequent hk hpr (by omega)

theorem product_bound (hk : k = 2 ∨ k = 3) (hn : 2 ≤ n)
    (s : Finset ℕ) (hs : s ⊆ n.primeFactors) :
    (∏ p ∈ s, width n p * bot k p) ≤
      (∏ p ∈ s, p^(n.factorization p) * top k p) * 100^(few n k) := by
  have h := Finset.prod_le_prod' (s := s) (fun p hp => per_factor hk hn (hs hp))
  rw [Finset.prod_mul_distrib (f := fun p => p^(n.factorization p) * top k p),
    ← Finset.prod_filter, Finset.prod_const] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Finset.card_le_card (Finset.filter_subset_filter _ hs))))

theorem factor_bound (hk : k = 2 ∨ k = 3) (hn : 2 ≤ n) (ha : a n = n)
    (hp : p ∈ n.primeFactors) :
    p^(n.factorization p) * top k p <
      budget k * 100^(few n k) * (width n p * bot k p) := by
  let v (q : ℕ) := q^(n.factorization q) * top k q
  let w (q : ℕ) := width n q * bot k q
  have top_pos (q : ℕ) : 0 < top k q := (bot_pos k q).trans_le (saving hk q)
  have h : (∏ q ∈ n.primeFactors, v q) < budget k * ∏ q ∈ n.primeFactors, w q := by
    dsimp only [v,w]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, mul_left_comm (budget k)]
    exact Nat.mul_lt_mul_of_lt_of_le (fixed_size hn ha) (allowance hk _)
      ((Finset.prod_pos (fun q _ => top_pos q)).trans_le (allowance hk _))
  have t : (∏ q ∈ n.primeFactors.erase p, w q) ≤
      (∏ q ∈ n.primeFactors.erase p, v q) * 100^(few n k) :=
    product_bound hk hn _ (Finset.erase_subset _ _)
  rw [← Finset.mul_prod_erase _ v hp, ← Finset.mul_prod_erase _ w hp] at h
  have hp' : 0 < ∏ q ∈ n.primeFactors.erase p, v q := by
    refine Finset.prod_pos (fun q hq => Nat.mul_pos (pow_pos ?_ _) (top_pos q))
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).pos
  apply (Nat.mul_lt_mul_right hp').mp
  refine h.trans_le ?_
  refine le_trans (Nat.mul_le_mul_left (budget k) (Nat.mul_le_mul_left (w p) t)) ?_
  change _ ≤ budget k * 100^(few n k) * w p * _
  exact le_of_eq (by ac_rfl)

theorem exponent_bound (hk : k = 2 ∨ k = 3) (hn : 2 ≤ n) (ha : a n = n)
    (hp : p ∈ n.primeFactors) (he : k ≤ n.factorization p) :
    10 * p^(n.factorization p-k) < budget k * 100^(few n k) * shift (n.factorization p) := by
  have h := factor_bound hk hn ha hp
  apply (Nat.mul_lt_mul_right (Nat.mul_pos (shift_pos p) (bot_pos k p))).mp
  calc
    _ = p^(n.factorization p-k) * (10 * shift p * bot k p) := by ac_rfl
    _ ≤ p^(n.factorization p-k) * (p^k * top k p) :=
      Nat.mul_le_mul_left _ (leading hk (Nat.prime_of_mem_primeFactors hp))
    _ = p^(n.factorization p) * top k p := by rw [← mul_assoc, Nat.pow_sub_mul_pow _ he]
    _ < _ := h.trans_eq (by unfold width; ac_rfl)

theorem prime_bound (hk : k = 2 ∨ k = 3) (hn : 2 ≤ n) (ha : a n = n)
    (hp : p ∈ n.primeFactors) (he : k ≤ n.factorization p) (hbig : p ∉ small k) :
    p^k < budget k * 100^(few n k) * (shift p * 10) := by
  have h := factor_bound hk hn ha hp
  simp only [top, bot, if_neg hbig, mul_one, width] at h
  have h' := exp_cover hk (Nat.prime_of_mem_primeFactors hp).two_le he
  apply (Nat.mul_lt_mul_left (pow_pos (Nat.prime_of_mem_primeFactors hp).pos
    (n.factorization p - k))).mp
  rw [Nat.pow_sub_mul_pow _ he]
  exact h.trans_le (le_trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left (shift p) h')) (le_of_eq (by ring)))

private theorem exponential (x c b : ℕ) (h : c * b ≤ 2^x) (hb : 1 ≤ b) (t : ℕ) :
    c * (b+t) ≤ 2^(x+t) := by
  induction t with
  | zero => simpa
  | succ t ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, pow_succ]
    have := Nat.mul_le_mul_left c hb
    nlinarith

private theorem large_two (e s : ℕ) (he : 27 + 7*s ≤ e) :
    2500000 * 100^s * shift e ≤ 10 * 2^(e-2) := by
  by_cases e' : e < 100
  · have hp : 100^s ≤ 128^s := Nat.pow_le_pow_left (by decide) _
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 25 + 7*s ≤ e-2)
    rw [pow_add, pow_mul] at hh
    refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) (shift_le_hundred e')) ?_
    exact le_trans (by norm_num; omega : 2500000 * 128^s * 100 ≤ 10 * (2^25 * (2^7)^s))
      (Nat.mul_le_mul_left _ hh)
  have base : 2500000 * 100^s * e ≤ 2^(e-2) := by
    by_cases hs : s < 8
    · have ht := exponential 98 (2500000 * 100^7) 100 (by decide) (by decide) (e-100)
      rw [show 100+(e-100)=e by omega, show 98+(e-100)=e-2 by omega] at ht
      exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) (show s ≤ 7 by omega)))) ht
    · have hh : ∀ i : ℕ, 8 ≤ i → 2500000 * 100^i * (27+7*i) ≤ 2^(25+7*i) := by
        intro i hi
        induction i, hi using Nat.le_induction with
        | base => decide
        | succ i hi ih =>
          rw [pow_succ, show 25+7*(i+1) = 25+7*i+7 by omega, pow_add]
          have ht := Nat.mul_le_mul_left (2500000 * 100^i)
            (show 100*(27+7*(i+1)) ≤ (27+7*i)*2^7 by omega)
          rw [← mul_assoc, ← mul_assoc] at ht
          rw [← mul_assoc 2500000 (100^i) 100]
          exact ht.trans (Nat.mul_le_mul_right _ ih)
      have ht := exponential _ _ _ (hh s (by omega)) (by omega) (e-(27+7*s))
      rw [show 27+7*s+(e-(27+7*s))=e by omega, show 25+7*s+(e-(27+7*s))=e-2 by omega] at ht
      exact ht
  refine le_trans (Nat.mul_le_mul_left _ (shift_le (by omega : 0 < e))) ?_
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ base

theorem three_bounds (hn : 2 ≤ n) (ha : a n = n) (hf : few n 3 = 0)
    (hp : p ∈ n.primeFactors) (he : 3 ≤ n.factorization p) :
    p ≤ 31 ∧ n.factorization p ≤ 11 := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  constructor
  · by_contra! h
    have hp37 : 37 ≤ p := by
      by_contra! h'
      interval_cases p <;> revert hpr <;> decide +kernel
    have hb : p ∉ small 3 := by simp [small]; omega
    have hc := prime_bound (.inr rfl) hn ha hp he hb
    rw [hf, pow_zero, mul_one, show budget 3 = 47 from rfl] at hc
    have hd : p^2 < 4700 := by
      apply (Nat.mul_lt_mul_left hpr.pos).mp
      have := shift_le hpr.pos
      nlinarith
    have h₁ := shift_le_hundred (by nlinarith : p < 100)
    have h₂ := Nat.pow_le_pow_left hp37 3
    omega
  · by_contra! h
    have ht := exponent_bound (.inr rfl) hn ha hp he
    rw [hf, pow_zero, mul_one, show budget 3 = 47 from rfl] at ht
    let e := n.factorization p
    have he' : 12 ≤ e := h
    have h₁ := Nat.pow_le_pow_left hpr.two_le (e-3)
    have h₂ : 47*shift e ≤ 10*2^(e-3) := by
      by_cases h' : e < 100
      · have h₃ := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 ≤ e-3)
        have h₄ := shift_le_hundred h'
        omega
      · have h₃ := exponential 97 47 100 (by decide) (by decide) (e-100)
        rw [show 100+(e-100)=e by omega, show 97+(e-100)=e-3 by omega] at h₃
        have h₄ := shift_le (by omega : 0 < e)
        omega
    exact ht.not_ge (h₂.trans (Nat.mul_le_mul_left _ h₁))

end Weight

open Weight in
/-- With s prime factors occurring exactly once, every other prime is below
250000000 * 100^s, and no exponent is greater than 26 + 7*s. -/
theorem repeated_bound {n p : ℕ} (hn : 2 ≤ n) (ha : a n = n) (hp : p ∈ n.primeFactors)
    (he : 2 ≤ n.factorization p) :
    p < 250000000 * 100^(few n 2) ∧ n.factorization p ≤ 26 + 7*few n 2 := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  constructor
  · by_cases h : p ∈ small 2
    · have hs : ∀ q ∈ small 2, q ≤ 31 := by decide +kernel
      have ht := hs p h
      have hw := pow_pos (by decide : 0 < 100) (few n 2)
      omega
    · have hc := prime_bound (.inl rfl) hn ha hp he h
      rw [show budget 2 = 2500000 from rfl] at hc
      apply (Nat.mul_lt_mul_left hpr.pos).mp
      rw [← pow_two]
      exact hc.trans_le ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 10
        (shift_le hpr.pos))).trans (le_of_eq (by ring)))
  · by_contra! hh
    have ht := exponent_bound (.inl rfl) hn ha hp he
    rw [show budget 2 = 2500000 from rfl] at ht
    exact ht.not_ge ((Weight.large_two _ _ (by omega)).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left hpr.two_le _)))

end DecimalFixedPoint
