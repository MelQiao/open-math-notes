import Erdos686.ProjectionPair

/-!
# From the prime-power comparisons to logarithms

All sums over primes and exponents are finite. Their cutoff N can be
any integer above all entries, sums and differences used in the proof.
-/

noncomputable section
open Finset

namespace Erdos686.Projection

def tally (N : ℕ) (f : ℕ → ℝ) :=
  ∑ p ∈ N.primesLE, Real.log p * ∑ i ∈ Ico 1 N, f (p ^ i)

def psi (N k : ℕ) := tally N (fun q => if q ≤ k then 1 else 0)

def fact (k : ℕ) := Real.log k.factorial

lemma tally_add (N : ℕ) (f g : ℕ → ℝ) :
    tally N (fun q => f q + g q) = tally N f + tally N g := by
  simp only [tally, sum_add_distrib, mul_add]

lemma tally_sub (N : ℕ) (f g : ℕ → ℝ) :
    tally N (fun q => f q - g q) = tally N f - tally N g := by
  simp only [tally, sum_sub_distrib, mul_sub]

lemma tally_smul (N : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    tally N (fun q => a * f q) = a * tally N f := by
  unfold tally
  rw [mul_sum]
  exact sum_congr rfl fun p _ => by rw [← mul_sum, mul_left_comm]

lemma tally_mono {N : ℕ} {f g : ℕ → ℝ} (h : ∀ q, 0 < q → f q ≤ g q) :
    tally N f ≤ tally N g := by
  apply sum_le_sum
  intro p hp
  have h₀ := (Nat.mem_primesLE.mp hp).2.pos
  apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (by exact_mod_cast h₀))
  exact sum_le_sum fun i _ => h _ (pow_pos h₀ i)

private lemma log_factorization {x N : ℕ} (hx : 0 < x) (hN : x ≤ N) :
    ∑ p ∈ N.primesLE, Real.log p * x.factorization p = Real.log x := by
  have hs : x.primeFactors ⊆ N.primesLE := by
    intro p hp
    obtain ⟨a, b, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hx b).trans hN, a⟩
  have he : ∏ p ∈ N.primesLE, (p : ℝ) ^ x.factorization p = x := by
    rw [← prod_subset hs (f := fun p : ℕ => (p : ℝ) ^ x.factorization p) (by
      intro p hp h
      have hd : ¬p ∣ x := fun h' =>
        h (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp hp).2, h', hx.ne'⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hd, pow_zero])]
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hx.ne').symm
  rw [← he, Real.log_prod]
  · apply sum_congr rfl
    intro p _
    rw [Real.log_pow, mul_comm]
  · intro p hp
    have := (Nat.mem_primesLE.mp hp).2.pos
    positivity

private lemma exponent_sum {x N p : ℕ} (hx : 0 < x) (hN : x ≤ N) (hp : p.Prime) :
    ∑ i ∈ Ico 1 N, (if p^i ∣ x then (1:ℝ) else 0) = x.factorization p := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one,
    Nat.factorization_eq_card_pow_dvd_of_lt hp hx (hN.trans_lt (Nat.lt_pow_self hp.one_lt))]

private lemma at_prime {s : Finset ℕ} {N p : ℕ} (f : ℕ → ℝ)
    (hs : ∀ x ∈ s, 0 < x ∧ x ≤ N) (hp : p.Prime) :
    ∑ i ∈ Ico 1 N, ∑ x ∈ multiples s (p^i), f x =
    ∑ x ∈ s, f x * x.factorization p := by
  simp only [multiples, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [← exponent_sum (hs x hx).1 (hs x hx).2 hp, mul_sum]
  simp

lemma tally_mass {s : Finset ℕ} {N : ℕ} (f : ℕ → ℝ)
    (hs : ∀ x ∈ s, 0 < x ∧ x ≤ N) :
    tally N (fun q => ∑ x ∈ multiples s q, f x) = mass s f := by
  have h₀ : tally N (fun q => ∑ x ∈ multiples s q, f x) =
      ∑ p ∈ N.primesLE, ∑ x ∈ s, f x * (Real.log p * x.factorization p) := by
    apply sum_congr rfl
    intro p hp
    rw [at_prime f hs (Nat.mem_primesLE.mp hp).2, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [h₀, sum_comm]
  exact sum_congr rfl fun x hx => by rw [← mul_sum, log_factorization (hs x hx).1 (hs x hx).2]

lemma tally_floor {k N : ℕ} (hk : k ≤ N) :
    tally N (fun q => ((k/q : ℕ) : ℝ)) = fact k := by
  have he : ∀ x ∈ block 0 k, 0 < x ∧ x ≤ N := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hx
    exact ⟨h₁, by omega⟩
  calc
    _ = tally N (fun q => ∑ _ ∈ multiples (block 0 k) q, (1 : ℝ)) := by
      apply sum_congr rfl
      intro p hp
      congr 1
      apply sum_congr rfl
      intro i _
      dsimp only
      rw [sum_const, card_block (pow_pos (Nat.mem_primesLE.mp hp).2.pos i)]
      simp
    _ = mass (block 0 k) (fun _ => 1) := tally_mass _ he
    _ = _ := by
      have e : (∏ i ∈ block 0 k, i) = k.factorial := by
        rw [Nat.factorial_eq_prod_range_add_one]
        symm
        refine prod_bij (fun i _ => i+1) ?_ (fun _ _ _ _ h => Nat.succ.inj h) ?_ (fun _ _ => rfl)
        · intro i hi
          exact mem_Ioc.mpr ⟨Nat.succ_pos _, by simpa using mem_range.mp hi⟩
        · intro i hi
          obtain ⟨a,b⟩ := mem_Ioc.mp hi
          exact ⟨i-1, mem_range.mpr (by omega), by omega⟩
      rw [fact, ← e, Nat.cast_prod, Real.log_prod (fun i hi => by
        have := (he i hi).1
        positivity)]
      simp only [mass, one_mul]

private lemma count_prime {n k p N : ℕ} (hp : p.Prime) (hN : n+k ≤ N) :
    ∑ i ∈ Ico 1 N, (count n k (p^i) : ℝ) =
      ((∏ x ∈ block n k, x).factorization p : ℝ) := by
  have hs : ∀ x ∈ block n k, 0 < x ∧ x ≤ N := by
    intro x hx
    obtain ⟨a,b⟩ := mem_Ioc.mp hx
    exact ⟨by omega, by omega⟩
  rw [Nat.factorization_prod_apply (fun x hx => (hs x hx).1.ne')]
  simpa [count] using at_prime (fun _ => 1) hs hp


private lemma allowance_floor (k q : ℕ) (hq : 0 < q) :
    allowance (k/q) = (if q ≤ k then 1 else 0) +
      2/5 * (if q ≤ k/2 then 1 else 0) + 1/10 * (if q ≤ k/3 then 1 else 0) := by
  have h2 : 2 ≤ k/q ↔ q ≤ k/2 := by
    rw [Nat.le_div_iff_mul_le hq, Nat.le_div_iff_mul_le (by decide : 0 < 2), mul_comm 2]
  have h3 : 3 ≤ k/q ↔ q ≤ k/3 := by
    rw [Nat.le_div_iff_mul_le hq, Nat.le_div_iff_mul_le (by decide : 0 < 3), mul_comm 3]
  have h1 : 1 ≤ k/q ↔ q ≤ k := by rw [Nat.le_div_iff_mul_le hq, one_mul]
  simp only [allowance, h1, h2, h3, mul_ite, mul_one, mul_zero]

lemma tally_psi {N k : ℕ} (hk : k ≤ N) :
    tally N (fun q => (k:ℝ)^2 * saving (k/q)) =
      (k:ℝ)^2 * (2 * (root3 - 1) *
        (fact k - (psi N k + 2/5 * psi N (k/2) + 1/10 * psi N (k/3)))) := by
  have he : tally N (fun q => allowance (k/q)) =
      psi N k + 2/5 * psi N (k/2) + 1/10 * psi N (k/3) := by
    unfold psi
    rw [← tally_smul, ← tally_smul, ← tally_add, ← tally_add]
    apply sum_congr rfl
    intro p hp
    congr 1
    exact sum_congr rfl fun i _ => allowance_floor k _ (pow_pos (Nat.mem_primesLE.mp hp).2.pos i)
  simp only [saving, tally_smul, tally_sub, tally_floor hk, he]

private lemma compare_prime {n m k N p : ℕ} (hm : n+k ≤ m) (hN : m+k ≤ N)
    (h : 4 * (∏ x ∈ block n k, x) = ∏ y ∈ block m k, y) (hp : p.Prime) :
    ∑ i ∈ Ico 1 N, (source n k (p^i) + source m k (p^i) + (k:ℝ)^2 * saving (k/p^i)) ≤
      (∑ i ∈ Ico 1 N, target n m k (p^i)) + 2 * (k:ℝ)^2 * Nat.factorization 4 p := by
  obtain ⟨b, hb, hh⟩ := prime_charge hm hp.pos
  have e := sum_le_sum (s := Ico 1 N) (fun i _ => hh i)
  have hn : (∏ x ∈ block n k, x) ≠ 0 := prod_ne_zero_iff.mpr (by
    intro x hx
    have := (mem_Ioc.mp hx).1
    omega)
  rw [sum_add_distrib (s := Ico 1 N) (f := fun i => target n m k (p^i)),
    ← mul_sum, sum_sub_distrib, count_prime hp (by omega : n+k ≤ N), count_prime hp hN,
    ← h, Nat.factorization_mul (by decide : 4 ≠ 0) hn, Finsupp.add_apply, Nat.cast_add] at e
  have bnd := mul_le_mul_of_nonneg_right (abs_le.mp hb).1
    (Nat.cast_nonneg (α := ℝ) (Nat.factorization 4 p))
  simp only [sum_add_distrib, mul_comm (saving _)] at e ⊢
  linarith only [e, bnd]

theorem weighted {n m k N : ℕ} (hm : n+k ≤ m) (hN : n+m+2*k ≤ N) (h₄ : 4 ≤ N)
    (h : 4 * (∏ x ∈ block n k, x) = ∏ y ∈ block m k, y) :
    mass (block n k) (value n k) + mass (block m k) (value m k) +
      (k:ℝ)^2 * (2 * (root3 - 1) *
        (fact k - (psi N k + 2/5 * psi N (k/2) + 1/10 * psi N (k/3)))) ≤
      mass (band (m-n) k) (cap (m-n) (root3*k)) +
      mass (band (n+m+k+1) k) (cap (n+m+k+1) k) + 2 * (k:ℝ)^2 * Real.log 4 := by
  have e : tally N (fun q => source n k q + source m k q + (k:ℝ)^2 * saving (k/q)) ≤
      tally N (target n m k) + 2 * (k:ℝ)^2 *
        ∑ p ∈ N.primesLE, Real.log p * Nat.factorization 4 p := by
    unfold tally
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have hp' := (Nat.mem_primesLE.mp hp).2
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp'.pos)
    refine le_trans (mul_le_mul_of_nonneg_left
      (compare_prime hm (by omega : m+k ≤ N) h hp') hlog) ?_
    exact le_of_eq (by ring)
  have bnd (x : ℕ) (hx : x+k ≤ N) : ∀ z ∈ block x k, 0 < z ∧ z ≤ N := by
    intro z hz
    obtain ⟨a,b⟩ := mem_Ioc.mp hz
    omega
  have band_bound (x : ℕ) (hx : x+k-1 ≤ N) : ∀ z ∈ band x k, 0 < z ∧ z ≤ N := by
    intro z hz
    obtain ⟨a,b⟩ := mem_Ioc.mp hz
    omega
  rw [tally_add, tally_add, tally_psi (by omega : k ≤ N),
    log_factorization (by decide) h₄, show ((4:ℕ):ℝ) = 4 by norm_num] at e
  unfold target source along at e
  rw [tally_add,
    tally_mass _ (bnd n (by omega)), tally_mass _ (bnd m (by omega)),
    tally_mass _ (band_bound (m-n) (by omega)), tally_mass _ (band_bound (n+m+k+1) (by omega))] at e
  exact e

end Erdos686.Projection
