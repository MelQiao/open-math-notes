import Erdos686.OddLinear

/-!
# The centered polynomial and its reduction rule

The linear factors have offsets `2*i-k-1`. For odd k exactly one
offset vanishes. Removing that factor leaves a polynomial U.
-/

noncomputable section
open Finset Polynomial
namespace Erdos686.OddLength

def offset (k i : ℕ) : ℤ := 2*i-k-1

def indices (k : ℕ) := (Icc 1 k).erase (k/2+1)

def F (k : ℕ) : ℤ[X] := ∏ i ∈ Icc 1 k, (X + C (offset k i))

def U (k : ℕ) : ℤ[X] := ∏ i ∈ indices k, (X + C (offset k i))

lemma indices_bound {k : ℕ} : (indices k).card ≤ k := by
  simpa [indices, Nat.card_Icc] using card_le_card (erase_subset (k/2+1) (Icc 1 k))

lemma offset_bound {k i : ℕ} (hi : i ∈ Icc 1 k) : |offset k i| ≤ (k:ℤ) := by
  obtain ⟨_,_⟩ := mem_Icc.mp hi
  unfold offset
  rw [abs_le]
  omega

lemma offset_ne {k i : ℕ} (hi : i ∈ indices k) : offset k i ≠ 0 := by
  have := (mem_erase.mp hi).1
  unfold offset
  omega

lemma factor {k : ℕ} (ho : Odd k) : F k = X * U k := by
  obtain ⟨t,ht⟩ := ho
  have hz : offset k (k/2+1) = 0 := by unfold offset; omega
  have hi : k/2+1 ∈ Icc 1 k := mem_Icc.mpr ⟨by omega, by omega⟩
  unfold F U indices
  rw [← mul_prod_erase _ _ hi, hz, map_zero, add_zero]

private lemma monic (k : ℕ) : (F k).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)

private lemma deg (k : ℕ) : (F k).natDegree = k := by
  unfold F
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
  simp only [natDegree_X_add_C]
  simp [Nat.card_Icc]

private lemma coeff_bound {k : ℕ} (s : Finset ℕ) (hs : s ⊆ Icc 1 k) (j : ℕ) :
    |(∏ i ∈ s, (X + C (offset k i))).coeff j| ≤ ((k:ℤ)+1)^s.card := by
  induction s using Finset.induction_on generalizing j with
  | empty => simp [coeff_one]; split <;> simp
  | @insert a s ha ih =>
    have hsub := (insert_subset_iff.mp hs).2
    have hb := offset_bound (insert_subset_iff.mp hs).1
    let p : ℤ[X] := ∏ i ∈ s, (X + C (offset k i))
    have hm : |(X*p).coeff j| ≤ ((k:ℤ)+1)^s.card := by
      cases j with
      | zero => rw [coeff_X_mul_zero, abs_zero]; positivity
      | succ j => rw [coeff_X_mul]; exact ih hsub j
    rw [prod_insert ha, card_insert_of_notMem ha, pow_succ', add_mul, coeff_add, coeff_C_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, add_mul, one_mul, add_comm (_ * _)]
    exact add_le_add hm (mul_le_mul hb (ih hsub j) (by positivity) (by positivity))

lemma centered_eval (k n : ℕ) :
    (F k).eval (↑(2*n+k+1) : ℤ) = 2^k * ↑(∏ i ∈ Icc 1 k, (n+i)) := by
  unfold F
  rw [eval_prod, Nat.cast_prod, show (2:ℤ)^k = ∏ _ ∈ Icc 1 k, (2:ℤ) by simp [Nat.card_Icc],
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp [offset]
  ring

lemma centered_eq {k n m : ℕ}
    (h : (4 : ℚ) = (∏ i ∈ Icc 1 k, (m+i)) / (∏ i ∈ Icc 1 k, (n+i))) :
    (F k).eval (↑(2*m+k+1) : ℤ) = 4 * (F k).eval (↑(2*n+k+1) : ℤ) := by
  have hp : 0 < ∏ i ∈ Icc 1 k, (n+i) := by
    apply prod_pos
    intro i hi
    have := (mem_Icc.mp hi).1
    omega
  have he : (4:ℤ) * ↑(∏ i ∈ Icc 1 k, (n+i)) = ↑(∏ i ∈ Icc 1 k, (m+i)) := by
    exact_mod_cast (eq_div_iff (by positivity)).mp h
  rw [centered_eval, centered_eval, ← he]; ring

def red (k j : ℕ) : ℤ[X] :=
  (if j = 0 then C 4 * F k else 0) - C ((F k).coeff j)

def redBound (k : ℕ) := 5 * (k+1)^k

lemma red_zero {k : ℕ} (ho : Odd k) : (red k 0).coeff 0 = 0 := by
  rw [red, if_pos rfl, coeff_sub, coeff_C_mul, factor ho, coeff_X_mul_zero]
  simp

lemma red_bound (k j i : ℕ) : |(red k j).coeff i| ≤ (redBound k : ℤ) := by
  have hb (r) : |(F k).coeff r| ≤ ((k:ℤ)+1)^k := by
    simpa only [F, Nat.card_Icc, Nat.add_sub_cancel] using
      coeff_bound (Icc 1 k) Subset.rfl r
  rw [red, coeff_sub]
  refine (abs_sub _ _).trans ?_
  calc
    _ ≤ 4*((k:ℤ)+1)^k + ((k:ℤ)+1)^k := by
      apply add_le_add
      · split
        · rw [coeff_C_mul, abs_mul, abs_of_pos (by norm_num : (0:ℤ) < 4)]
          exact mul_le_mul_of_nonneg_left (hb i) (by norm_num)
        · rw [coeff_zero, abs_zero]; positivity
      · rw [coeff_C]; split
        · exact hb j
        · rw [abs_zero]; positivity
    _ = _ := by simp only [redBound, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
                  Nat.cast_ofNat]; ring

lemma reduce {k : ℕ} {x y : ℤ} (hk : 0 < k)
    (he : (F k).eval y = 4 * (F k).eval x) :
    ∑ j ∈ range k, (red k j).eval x * y^j = y^k := by
  have ht := (monic k).coeff_natDegree
  rw [deg] at ht
  have e := eval_eq_sum_range (p := F k) y
  rw [deg, sum_range_succ, ht, one_mul, he] at e
  simp only [red, eval_sub, eval_C, sub_mul, sum_sub_distrib]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hk) (fun j _ hj => by rw [if_neg hj]; simp),
    if_pos rfl, eval_mul, eval_C, pow_zero, mul_one, e]
  ring

end Erdos686.OddLength
