import Erdos686.ProjectionGrid

/-!
# Matching multiples on two blocks

For each prime there is one signed correction to the pointwise comparison.
It accounts for the prime powers that occur on only one side above k.
-/

noncomputable section
open Finset

namespace Erdos686.Projection

def count (n k q : ℕ) := #(multiples (block n k) q)

def source (n k q : ℕ) := ∑ x ∈ multiples (block n k) q, value n k x

def along (c k q : ℕ) (w : ℝ) := ∑ z ∈ multiples (band c k) q, cap c w z

def target (n m k q : ℕ) :=
  along (m-n) k q (root3 * k) + along (n+m+k+1) k q k

lemma target_nonneg (n m k q : ℕ) : 0 ≤ target n m k q :=
  add_nonneg (sum_nonneg fun _ _ => cap_nonneg _ _ _) (sum_nonneg fun _ _ => cap_nonneg _ _ _)

private lemma pair_value {n m k q x y : ℕ} (hm : n+k ≤ m)
    (hx : x ∈ multiples (block n k) q) (hy : y ∈ multiples (block m k) q) :
    y-x ∈ multiples (band (m-n) k) q ∧
    x+y ∈ multiples (band (n+m+k+1) k) q ∧
    value n k x + value m k y ≤ cap (m-n) (root3*k) (y-x) + cap (n+m+k+1) k (x+y) := by
  obtain ⟨hx, hdx⟩ := mem_filter.mp hx
  obtain ⟨hy, hdy⟩ := mem_filter.mp hy
  obtain ⟨ax, bx⟩ := mem_Ioc.mp hx
  obtain ⟨ay, by'⟩ := mem_Ioc.mp hy
  refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr (by omega), Nat.dvd_sub hdy hdx⟩,
    mem_filter.mpr ⟨mem_Ioc.mpr (by omega), dvd_add hdx hdy⟩, ?_⟩
  unfold cap value
  apply le_trans _ (add_le_add (le_max_right _ _) (le_max_right _ _))
  rw [Nat.cast_sub (by omega : n ≤ m), Nat.cast_sub (by omega : x ≤ y),
    mul_pow, root_sq]
  push_cast
  exact le_of_eq (by ring)

private lemma projections {n m k q : ℕ} (s : Finset ℕ) (f g : ℕ → ℕ) (a : ℕ → ℝ)
    (hf : Set.InjOn f ↑s) (hg : Set.InjOn g ↑s)
    (h : ∀ i ∈ s, f i ∈ multiples (band (m-n) k) q ∧
      g i ∈ multiples (band (n+m+k+1) k) q ∧
      a i ≤ cap (m-n) (root3*k) (f i) + cap (n+m+k+1) k (g i)) :
    ∑ i ∈ s, a i ≤ target n m k q := by
  have hx := sum_le_sum (s := s) (fun i hi => (h i hi).2.2)
  rw [sum_add_distrib, ← sum_image hf, ← sum_image hg] at hx
  apply le_trans hx
  apply add_le_add <;> apply sum_le_sum_of_subset_of_nonneg _
    (fun _ _ _ => cap_nonneg _ _ _)
  · exact image_subset_iff.mpr fun i hi => (h i hi).1
  · exact image_subset_iff.mpr fun i hi => (h i hi).2.1

private lemma fixed_left {n m k q x : ℕ} (hm : n+k ≤ m) (hx : x ∈ multiples (block n k) q) :
    count m k q * value n k x + source m k q ≤ target n m k q := by
  have hw : ∀ y ∈ multiples (block m k) q, x ≤ y := by
    intro y hy
    have := (mem_Ioc.mp (mem_filter.mp hx).1).2
    have := (mem_Ioc.mp (mem_filter.mp hy).1).1
    omega
  have h := projections (n := n) (m := m) (k := k) (q := q)
    (multiples (block m k) q) (fun y => y-x) (fun y => x+y)
    (fun y => value n k x + value m k y)
    (fun y hy z hz e => by
      have := hw y hy
      have := hw z hz
      dsimp at e
      omega) (fun _ _ _ _ e => Nat.add_left_cancel e) (fun _ => pair_value hm hx)
  rwa [sum_add_distrib, sum_const, nsmul_eq_mul] at h

private lemma fixed_right {n m k q y : ℕ} (hm : n+k ≤ m) (hy : y ∈ multiples (block m k) q) :
    count n k q * value m k y + source n k q ≤ target n m k q := by
  have hw : ∀ x ∈ multiples (block n k) q, x ≤ y := by
    intro x hx
    have := (mem_Ioc.mp (mem_filter.mp hx).1).2
    have := (mem_Ioc.mp (mem_filter.mp hy).1).1
    omega
  have h := projections (n := n) (m := m) (k := k) (q := q)
    (multiples (block n k) q) (fun x => y-x) (fun x => x+y)
    (fun x => value n k x + value m k y)
    (fun x hx z hz e => by
      have := hw x hx
      have := hw z hz
      dsimp at e
      omega) (fun _ _ _ _ e => Nat.add_right_cancel e) (fun _ hx => pair_value hm hx hy)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, add_comm] at h
  exact h

private lemma average {s : Finset ℕ} {f : ℕ → ℝ} {w z : ℝ} {c : ℕ}
    (hc : #s = c) (hp : 0 < c)
    (h : ∀ x ∈ s, c * f x + w ≤ z) :
    (∑ x ∈ s, f x) + w ≤ z := by
  have h' := sum_le_sum h
  rw [sum_add_distrib, ← mul_sum, sum_const, sum_const, hc, nsmul_eq_mul, nsmul_eq_mul,
    ← mul_add] at h'
  exact le_of_mul_le_mul_left h' (by positivity)

private lemma one_more {s : Finset ℕ} {f : ℕ → ℝ} {w z : ℝ} {c : ℕ} {x : ℕ}
    (hc : #s + 1 = c) (hx : x ∈ s)
    (h : ∀ y ∈ s, c * f y + w ≤ z) :
    (∑ y ∈ s, f y) + w + f x ≤ z := by
  have h' := add_le_add (sum_le_sum h) (h x hx)
  rw [sum_add_distrib, ← mul_sum, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at h'
  have e : (#s:ℝ) + 1 = c := by exact_mod_cast hc
  have h₀ : (0:ℝ) < c := by rw [← e]; positivity
  apply le_of_mul_le_mul_left _ h₀
  linarith only [h', congrArg (fun v => v * w) e, congrArg (fun v => v * z) e]


private lemma dense {k q : ℕ} {w : ℝ} (hq : 0 < q) (hm : 2 ≤ k/q)
    (hw : ∀ (t : ℝ) (j : ℕ), t*q = k → ((k/q:ℕ):ℝ) ≤ t → (j:ℝ) ≤ root3 * t →
      (q:ℝ)^2 * (lower t (k/q:ℕ) + lower (root3 * t) j) ≤ w) (n m : ℕ) :
    (count n k q = count m k q →
      source n k q + source m k q + saving (k/q) * (k:ℝ)^2 ≤ w) ∧
    (count n k q + 1 = count m k q → ∀ x ∈ multiples (block n k) q,
      source n k q + source m k q + value n k x + saving (k/q) * (k:ℝ)^2 ≤ w) := by
  let t := (k:ℝ)/q
  let j := ⌊root3 * t⌋₊
  have ht : t * q = k := div_mul_cancel₀ _ (by positivity)
  have hl : ((k/q:ℕ):ℝ) ≤ t := Nat.cast_div_le
  have hu : t ≤ ((k/q:ℕ):ℝ) + 1 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < q)).mpr
    exact_mod_cast (show k ≤ (k/q+1)*q by
      rw [mul_comm]
      exact (Nat.lt_mul_div_succ _ hq).le)
  have hj : (j:ℝ) ≤ root3*t := Nat.floor_le (by unfold root3; positivity)
  have hj' : root3*t ≤ j + 1 := (Nat.lt_floor_add_one _).le
  specialize hw t j ht hl hj
  have hs : saving (k/q) * (k:ℝ)^2 = (q:ℝ)^2 * (saving (k/q) * t^2) := by
    rw [← ht]
    ring
  have cn : k/q ≤ count n k q ∧ count n k q ≤ k/q+1 := count_bounds hq n k
  have cm : k/q ≤ count m k q ∧ count m k q ≤ k/q+1 := count_bounds hq m k
  have hu₁ : source m k q ≤ (q:ℝ)^2 * upper t (count m k q) := block_upper hq m k ht
  constructor
  · intro hc
    have h₁ : source n k q ≤ (q:ℝ)^2 * upper t (count n k q) := block_upper hq n k ht
    rw [hc] at h₁
    have h₂ : (count m k q : ℝ) ≤ t+1 := le_trans (by exact_mod_cast cm.2)
      (add_le_add_left hl 1)
    have he := equal_count hm hl hu (Nat.cast_nonneg (count m k q)) h₂ (Nat.cast_nonneg j) hj hj'
    linarith only [hs, hw, hu₁, h₁, mul_le_mul_of_nonneg_left he (sq_nonneg (q:ℝ))]
  · intro hc x hx
    have h₁ : source n k q + value n k x ≤ (q:ℝ)^2 *
        (upper t (count n k q) + 2*t^2 - loss (count n k q)) :=
      block_extra hq n k ht (mem_filter.mp hx).2
    rw [show count n k q = k/q by omega] at h₁
    rw [show count m k q = k/q+1 by omega, Nat.cast_add, Nat.cast_one] at hu₁
    have he := different_count hm hl hu hj hj'
    linarith only [hs, hw, hu₁, h₁, mul_le_mul_of_nonneg_left he (sq_nonneg (q:ℝ))]

private lemma small {n m k q : ℕ} {b : ℝ} (hm : n+k ≤ m)
    (hq : 0 < q) (hl : q ≤ k)
    (hn : ∃ x ∈ multiples (block n k) q, b ≤ value n k x)
    (hy : ∃ y ∈ multiples (block m k) q, -b ≤ value m k y) :
    source n k q + source m k q + saving (k/q) * (k:ℝ)^2 ≤
      target n m k q + b * ((count n k q : ℝ) - count m k q) := by
  have hk := hq.trans_le hl
  have hp : 1 ≤ k/q := (Nat.le_div_iff_mul_le hq).mpr (by simpa)
  have cn : k/q ≤ count n k q ∧ count n k q ≤ k/q+1 := count_bounds hq n k
  have cm : k/q ≤ count m k q ∧ count m k q ≤ k/q+1 := count_bounds hq m k
  have ht (t : ℝ) (j : ℕ) (he : t*q = k) (ht : ((k/q:ℕ):ℝ) ≤ t)
      (hj : (j:ℝ) ≤ root3*t) :
      (q:ℝ)^2 * (lower t (k/q:ℕ) + lower (root3 * t) j) ≤ target n m k q := by
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    have hd : root3 * k < 2 * k := mul_lt_mul_of_pos_right (by linarith [root_bounds.2]) hk'
    rw [mul_add, add_comm]
    exact add_le_add (cap_lower hq (by omega) hd (by rw [mul_assoc, he]) hj)
      (cap_lower hq (by omega) (by linarith) he ht)
  obtain ⟨x, hx, bx⟩ := hn
  obtain ⟨y, hy, by'⟩ := hy
  rcases lt_trichotomy (count n k q) (count m k q) with hc | hc | hc
  · have e : count n k q + 1 = count m k q := by omega
    have h : source n k q + source m k q + value n k x + saving (k/q) * (k:ℝ)^2 ≤
        target n m k q := by
      by_cases h₁ : 2 ≤ k/q
      · exact (dense hq h₁ ht n m).2 e x hx
      · have hz : saving (k/q) = 0 := by
          norm_num [saving, allowance, show k/q=1 by omega]
        rw [hz, zero_mul, add_zero]
        exact one_more e hx (fun _ hw => fixed_left hm hw)
    rw [← e, Nat.cast_add, Nat.cast_one]
    linarith only [h, bx]
  · rw [hc, sub_self, mul_zero, add_zero]
    by_cases h₁ : 2 ≤ k/q
    · exact (dense hq h₁ ht n m).1 hc
    · have hz : saving (k/q) = 0 := by
        norm_num [saving, allowance, show k/q=1 by omega]
      rw [hz, zero_mul, add_zero]
      exact average hc (by omega) (fun _ hw => fixed_left hm hw)
  · have e : count m k q + 1 = count n k q := by omega
    have h : source m k q + source n k q + value m k y + saving (k/q) * (k:ℝ)^2 ≤
        target n m k q := by
      by_cases h₁ : 2 ≤ k/q
      · exact (dense hq h₁ ht m n).2 e y hy
      · have hz : saving (k/q) = 0 := by
          norm_num [saving, allowance, show k/q=1 by omega]
        rw [hz, zero_mul, add_zero]
        exact one_more e hy (fun _ hw => fixed_right hm hw)
    rw [← e, Nat.cast_add, Nat.cast_one]
    linarith only [h, by']

private lemma zero_source {n k q : ℕ} (h : count n k q = 0) : source n k q = 0 := by
  unfold source
  rw [card_eq_zero.mp h, sum_empty]

private lemma nested {n k p i j : ℕ} (hle : i ≤ j) :
    multiples (block n k) (p ^ j) ⊆ multiples (block n k) (p ^ i) := by
  intro x hx
  obtain ⟨h, h'⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h, (pow_dvd_pow p hle).trans h'⟩

private lemma sparse_card {n k q : ℕ} (hl : k < q) : count n k q ≤ 1 := by
  have h := (count_bounds (lt_of_le_of_lt (Nat.zero_le _) hl) n k).2
  rwa [Nat.div_eq_of_lt hl, zero_add] at h

private lemma unique_high {n k p i j x y : ℕ}
    (hi : k < p ^ i) (hj : k < p ^ j)
    (hx : x ∈ multiples (block n k) (p ^ i))
    (hy : y ∈ multiples (block n k) (p ^ j)) : x = y := by
  rcases le_total i j with he | he
  · exact card_le_one.mp (sparse_card hi) x hx y (nested he hy)
  · exact card_le_one.mp (sparse_card hj) x (nested he hx) y hy

private lemma low_point {n k q : ℕ} (h : 0 < q) (hl : q ≤ k) :
    ∃ x ∈ multiples (block n k) q, 0 ≤ value n k x := by
  have h₁ : 1 ≤ k/q := (Nat.le_div_iff_mul_le h).mpr (by simpa)
  obtain ⟨x, hx⟩ := card_pos.mp (h₁.trans (count_bounds h n k).1)
  exact ⟨x, hx, (value_bounds (mem_filter.mp hx).1).1⟩

private def extra (n m k p : ℕ) := ∃ i, k < p^i ∧ 0 < count n k (p^i) ∧ count m k (p^i) = 0

private lemma extra_asymm {n m k p : ℕ} (h : extra n m k p) : ¬extra m n k p := by
  rintro ⟨j, _, hj, hj'⟩
  obtain ⟨i, _, hi, hi'⟩ := h
  rcases le_total i j with e | e
  · have : count m k (p^j) ≤ count m k (p^i) := card_le_card (nested e)
    omega
  · have : count n k (p^i) ≤ count n k (p^j) := card_le_card (nested e)
    omega

private lemma one_charge (n m k p : ℕ) (hp : 0 < p) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ 2 * (k:ℝ)^2 ∧
      (¬extra n m k p → b = 0) ∧
      (∀ i : ℕ, p^i ≤ k → ∃ x ∈ multiples (block n k) (p^i), b ≤ value n k x) ∧
      (∀ i : ℕ, k < p^i → 0 < count n k (p^i) → count m k (p^i) = 0 →
        source n k (p^i) = b) := by
  by_cases he : extra n m k p
  · obtain ⟨j, hj, hj', _⟩ := id he
    obtain ⟨x, hx⟩ := card_pos.mp hj'
    have h := value_bounds (mem_filter.mp hx).1
    refine ⟨value n k x, h.1, h.2, fun hn => (hn he).elim, ?_, ?_⟩
    · intro i hi
      have : i ≤ j := by
        by_contra! e
        have := Nat.le_of_dvd (pow_pos hp i) (pow_dvd_pow p e.le)
        omega
      exact ⟨x, nested this hx, le_rfl⟩
    · intro i hi hi' _
      obtain ⟨y, hy⟩ := card_pos.mp hi'
      have xy := unique_high hi hj hy hx
      have e : multiples (block n k) (p^i) = {x} := by
        ext z
        exact ⟨fun hz => mem_singleton.mpr (unique_high hi hj hz hx),
          fun hz => (mem_singleton.mp hz).symm ▸
            (xy ▸ hy : x ∈ multiples (block n k) (p^i))⟩
      rw [source, e, sum_singleton]
  · exact ⟨0, le_rfl, by positivity, fun _ => rfl,
      fun _ h => low_point (pow_pos hp _) h, fun i a b c => (he ⟨i, a, b, c⟩).elim⟩

/-- One correction works simultaneously at every power of p. -/
lemma prime_charge {n m k p : ℕ} (hm : n+k ≤ m) (hp : 0 < p) :
    ∃ b : ℝ, |b| ≤ 2 * (k:ℝ)^2 ∧ ∀ i : ℕ,
      source n k (p^i) + source m k (p^i) + saving (k / p^i) * (k:ℝ)^2 ≤
      target n m k (p^i) + b * ((count n k (p^i) : ℝ) - count m k (p^i)) := by
  obtain ⟨a, h₁, h₂, ha, al, au⟩ := one_charge n m k p hp
  obtain ⟨b, h₃, h₄, hb, bl, bu⟩ := one_charge m n k p hp
  refine ⟨a-b, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  intro i
  by_cases hl : p^i ≤ k
  · obtain ⟨x, hx, ax⟩ := al i hl
    obtain ⟨y, hy, by'⟩ := bl i hl
    exact small hm (pow_pos hp _) hl ⟨x, hx, by linarith⟩ ⟨y, hy, by linarith⟩
  have hh := lt_of_not_ge hl
  have hn : count n k (p^i) ≤ 1 := sparse_card hh
  have hy : count m k (p^i) ≤ 1 := sparse_card hh
  have hz : saving (k/p^i) = 0 := by norm_num [Nat.div_eq_of_lt hh, saving, allowance]
  rw [hz, zero_mul, add_zero]
  have ht := target_nonneg n m k (p^i)
  rcases lt_trichotomy (count n k (p^i)) (count m k (p^i)) with h | h | h
  · have h₀ : count n k (p^i) = 0 := by omega
    have h₁' : count m k (p^i) = 1 := by omega
    have he : extra m n k p := ⟨i, hh, by omega, h₀⟩
    rw [zero_source h₀, bu i hh (by omega) h₀, ha (extra_asymm he), h₀, h₁']
    push_cast
    linarith only [ht]
  · rw [h, sub_self, mul_zero, add_zero]
    rcases (Nat.eq_zero_or_pos (count m k (p^i))) with h₀ | h₀
    · rw [zero_source (h.trans h₀), zero_source h₀, add_zero]
      exact ht
    · exact average h h₀ (fun _ hw => fixed_left hm hw)
  · have h₀ : count m k (p^i) = 0 := by omega
    have h₁' : count n k (p^i) = 1 := by omega
    have he : extra n m k p := ⟨i, hh, by omega, h₀⟩
    rw [zero_source h₀, au i hh (by omega) h₀, hb (extra_asymm he), h₀, h₁']
    push_cast
    linarith only [ht]

end Erdos686.Projection
