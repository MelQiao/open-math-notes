import Erdos686.OddCenter

/-!
# Reduction in the second variable

At an integral point F(y) = 4F(x), rewrite U(y)^N as a polynomial
in y of degree below k with coefficients in ℤ[X] evaluated at x.
The constant coefficient at (0,0) stays nonzero throughout.
-/

noncomputable section
open Finset Polynomial
namespace Erdos686.OddLength

def Bounded (N B : ℕ) (p : ℤ[X]) := ∀ i < N, |p.coeff i| ≤ (B:ℤ)

lemma Bounded.mul {N B D : ℕ} {p q : ℤ[X]} (hp : Bounded N B p) (hq : Bounded N D q) :
    Bounded N (N*B*D) (p*q) := by
  intro i hi
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v => p.coeff u * q.coeff v)]
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _ ∈ range i.succ, (B:ℤ)*D := by
      apply sum_le_sum
      intro j hj
      have := mem_range.mp hj
      rw [abs_mul]
      exact mul_le_mul (hp j (by omega)) (hq _ (by omega)) (by positivity) (by positivity)
    _ = (i.succ:ℤ)*((B:ℤ)*D) := by simp
    _ ≤ _ := by
      rw [Nat.cast_mul, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)

lemma constant_mul (p q : ℤ[X]) : (p*q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v => p.coeff u * q.coeff v)]
  simp

private def shift (c : ℕ → ℤ[X]) (j : ℕ) := if j = 0 then 0 else c (j-1)

private def step (k : ℕ) (r : ℤ) (c : ℕ → ℤ[X]) (j : ℕ) :=
  C r * c j + shift c j + red k j * c (k-1)

def multiplier (k N : ℕ) := k + 1 + N * redBound k

private lemma step_bound {k N B : ℕ} {r : ℤ} (hr : |r| ≤ (k:ℤ))
    (c : ℕ → ℤ[X]) (hc : ∀ j < k, Bounded N B (c j)) (j : ℕ) (hj : j < k) :
    Bounded N (multiplier k N * B) (step k r c j) := by
  intro i hi
  have h₁ : |(shift c j).coeff i| ≤ (B:ℤ) := by
    unfold shift
    split
    · simp
    · exact hc _ (by omega) i hi
  have h₂ : Bounded N (redBound k) (red k j) := fun i _ => red_bound k j i
  have h₃ := h₂.mul (hc (k-1) (by omega)) i hi
  rw [step, coeff_add, coeff_add, coeff_C_mul]
  apply (abs_add_le _ _).trans
  rw [multiplier, add_mul, add_mul, one_mul, Nat.cast_add, Nat.cast_add, Nat.cast_mul k]
  refine add_le_add ((abs_add_le _ _).trans ?_) h₃
  rw [abs_mul]
  exact add_le_add (mul_le_mul hr (hc j hj i hi) (by positivity) (by positivity)) h₁

private lemma step_ne {k : ℕ} (ho : Odd k) {r : ℤ} (hr : r ≠ 0)
    (c : ℕ → ℤ[X]) (hc : (c 0).coeff 0 ≠ 0) : (step k r c 0).coeff 0 ≠ 0 := by
  rw [step, coeff_add, coeff_add, coeff_C_mul, constant_mul, red_zero ho, shift,
    if_pos rfl, coeff_zero, zero_mul, add_zero, add_zero]
  exact mul_ne_zero hr hc

private lemma shift_eval {k : ℕ} (hk : 0 < k) (x y : ℤ) (c : ℕ → ℤ[X]) :
    (∑ j ∈ range k, (shift c j).eval x * y^j) + (c (k-1)).eval x * y^k =
    y * ∑ j ∈ range k, (c j).eval x * y^j := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [sum_range_succ', sum_range_succ (fun j => (c j).eval x * y^j), mul_add, mul_sum]
  simp only [shift, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, if_true,
    eval_zero, zero_mul, add_zero, pow_succ]
  simp_rw [mul_left_comm y _, mul_comm y _]
  rfl

private lemma step_eval {k : ℕ} {x y : ℤ} (hk : 0 < k)
    (he : (F k).eval y = 4 * (F k).eval x) (r : ℤ) (c : ℕ → ℤ[X]) :
    ∑ j ∈ range k, (step k r c j).eval x * y^j =
      (y+r) * ∑ j ∈ range k, (c j).eval x * y^j := by
  simp only [step, eval_add, eval_mul, eval_C, add_mul, sum_add_distrib,
    mul_assoc, ← mul_sum, mul_left_comm _ ((c (k-1)).eval x) (y^_)]
  have hs := shift_eval hk x y c
  have hr := reduce hk he
  rw [hr, add_assoc, hs, add_comm]

private def Represents (k N B : ℕ) (x y z : ℤ) : Prop :=
  ∃ c : ℕ → ℤ[X], (c 0).coeff 0 ≠ 0 ∧ (∀ j < k, Bounded N B (c j)) ∧
    ∑ j ∈ range k, (c j).eval x * y^j = z

private lemma initial {k : ℕ} (hk : 0 < k) (N : ℕ) (x y : ℤ) :
    Represents k N 1 x y 1 := by
  refine ⟨fun j => if j = 0 then 1 else 0, by simp, ?_, ?_⟩
  · intro j _ i _
    dsimp only
    split
    · rw [coeff_one]; split <;> simp
    · simp
  · dsimp only
    rw [sum_eq_single_of_mem 0 (mem_range.mpr hk) (fun j _ hj => by rw [if_neg hj]; simp)]
    simp

private lemma mul_product {k N B : ℕ} {x y z : ℤ} (hk : 0 < k) (ho : Odd k)
    (he : (F k).eval y = 4 * (F k).eval x)
    (hc : Represents k N B x y z) (s : Finset ℕ) (hs : s ⊆ indices k) :
    Represents k N (multiplier k N ^ s.card * B) x y ((∏ i ∈ s, (y + offset k i))*z) := by
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | @insert i s hi ih =>
    obtain ⟨hi',hs'⟩ := insert_subset_iff.mp hs
    obtain ⟨c,h₁,h₂,h₃⟩ := ih hs'
    rw [card_insert_of_notMem hi, prod_insert hi, pow_succ', mul_assoc, mul_assoc]
    refine ⟨step k (offset k i) c, step_ne ho (offset_ne hi') c h₁,
      step_bound (offset_bound (mem_erase.mp hi').2) c h₂, ?_⟩
    rw [step_eval hk he, h₃]

def coeffBound (k N : ℕ) := multiplier k N ^ ((indices k).card * N)

lemma coeffBound_pos (k N : ℕ) : 0 < coeffBound k N := by
  unfold coeffBound multiplier
  positivity

lemma reduced_power {k : ℕ} {x y : ℤ} (hk : 0 < k) (ho : Odd k)
    (he : (F k).eval y = 4 * (F k).eval x) (N : ℕ) :
    ∃ c : ℕ → ℤ[X], (c 0).coeff 0 ≠ 0 ∧ (∀ j < k, Bounded N (coeffBound k N) (c j)) ∧
      ∑ j ∈ range k, (c j).eval x * y^j = ((U k).eval y)^N := by
  suffices h : ∀ d, Represents k N (multiplier k N ^ ((indices k).card * d)) x y
      (((U k).eval y)^d) from h N
  intro d
  induction d with
  | zero => simpa using initial hk N x y
  | succ d ih =>
    rw [Nat.mul_succ, add_comm, pow_add, pow_succ']
    simpa only [U,eval_prod,eval_add,eval_X,eval_C] using
      mul_product hk ho he ih (indices k) Subset.rfl

end Erdos686.OddLength
