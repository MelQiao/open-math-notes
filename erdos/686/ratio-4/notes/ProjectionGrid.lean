import Erdos686.ProjectionBounds

/-!
# Quadratic sums on the multiples in an interval

Coordinates here are the actual positive integers in a block or on a
projection. Doubling the coordinates accounts for half-integral centers.
-/

open Finset

noncomputable section
namespace Erdos686.Projection

def block (n k : ℕ) := Ioc n (n + k)

def band (c k : ℕ) := Ioc (c - k) (c + k - 1)

def multiples (s : Finset ℕ) (q : ℕ) := {x ∈ s | q ∣ x}

def value (n k x : ℕ) : ℝ := 2 * ((k : ℝ)^2 - (2 * x - (2*n + k + 1 : ℝ))^2)

def cap (c : ℕ) (w : ℝ) (x : ℕ) : ℝ := max 0 (w^2 - (2*x - 2*c : ℝ)^2)

lemma value_bounds {n k x : ℕ} (hx : x ∈ block n k) :
    0 ≤ value n k x ∧ value n k x ≤ 2 * (k : ℝ)^2 := by
  obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hx
  have h : 2*n + k + 1 - (k:ℝ) ≤ 2 * x := by
    have : (n:ℝ) + 1 ≤ x := by exact_mod_cast h₁
    linarith
  have h' : 2 * (x:ℝ) ≤ 2*n + k + 1 + k := by
    have : (x:ℝ) ≤ n + k := by exact_mod_cast h₂
    linarith
  unfold value
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')]
  · linarith only [sq_nonneg (2 * x - (2*n + k + 1 : ℝ))]

lemma cap_nonneg (c : ℕ) (w : ℝ) (x : ℕ) : 0 ≤ cap c w x := le_max_left _ _

lemma card_block {q : ℕ} (hq : 0 < q) (n k : ℕ) :
    #(multiples (block n k) q) = (n+k)/q - n/q := by
  rw [← Nat.card_Ioc]
  apply card_bij (fun x _ => x / q)
  · intro x hx
    obtain ⟨hx, hd⟩ := mem_filter.mp hx
    obtain ⟨a, b⟩ := mem_Ioc.mp hx
    exact mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hq).mpr (by
      rw [Nat.div_mul_cancel hd]
      exact a), Nat.div_le_div_right b⟩
  · intro x hx y hy e
    rw [← Nat.div_mul_cancel (mem_filter.mp hx).2, e, Nat.div_mul_cancel (mem_filter.mp hy).2]
  · intro x hx
    obtain ⟨a, b⟩ := mem_Ioc.mp hx
    exact ⟨x * q, mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨(Nat.div_lt_iff_lt_mul hq).mp a, (Nat.le_div_iff_mul_le hq).mp b⟩,
      dvd_mul_left _ _⟩, Nat.mul_div_cancel _ hq⟩

lemma count_bounds {q : ℕ} (hq : 0 < q) (n k : ℕ) :
    k / q ≤ #(multiples (block n k) q) ∧ #(multiples (block n k) q) ≤ k / q + 1 := by
  rw [card_block hq, Nat.add_div hq, Nat.add_assoc, Nat.add_sub_cancel_left]
  split <;> simp

lemma sum_block {q : ℕ} (hq : 0 < q) (n k : ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ multiples (block n k) q, f x =
    ∑ i ∈ range #(multiples (block n k) q), f ((n/q + 1 + i) * q) := by
  rw [card_block hq]
  symm
  apply sum_bij (fun i _ => (n/q + 1 + i) * q)
  · intro i hi
    have := mem_range.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨(Nat.div_lt_iff_lt_mul hq).mp (by omega), (Nat.le_div_iff_mul_le hq).mp (by omega)⟩,
      dvd_mul_left _ _⟩
  · intro i _ j _ e
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_right hq e)
  · intro x hx
    obtain ⟨hx, hd⟩ := mem_filter.mp hx
    obtain ⟨a, b⟩ := mem_Ioc.mp hx
    have hl : n/q < x/q := (Nat.div_lt_iff_lt_mul hq).mpr (by rwa [Nat.div_mul_cancel hd])
    have hu : x/q ≤ (n+k)/q := Nat.div_le_div_right b
    refine ⟨x/q - (n/q + 1), mem_range.mpr (by omega), ?_⟩
    rw [Nat.add_sub_of_le hl, Nat.div_mul_cancel hd]
  · exact fun _ _ => rfl

lemma parabola_sum (a d w : ℝ) (c : ℕ) :
    ∑ i ∈ range c, (w ^ 2 - (a + 2 * (i:ℝ) * d)^2) =
    c * w ^ 2 - (c ^ 3 - (c:ℝ)) * d^2 / 3 - c * (a + (c-1:ℝ)*d)^2 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private def offset (n k q : ℕ) : ℝ :=
  2 * (((n / q : ℕ) : ℝ) + 1) * q - (2 * n + k + 1 : ℝ)

private lemma block_identity {q : ℕ} (hq : 0 < q) (n k : ℕ) (t : ℝ) (ht : t*q = k) :
    let c := #(multiples (block n k) q)
    ∑ x ∈ multiples (block n k) q, value n k x =
      (q:ℝ)^2 * upper t c - 2 * c * (offset n k q + (c - 1:ℝ)*q)^2 := by
  intro c
  calc
    _ = 2 * ∑ i ∈ range c, ((k:ℝ)^2 - (offset n k q + 2 * (i:ℝ) * q)^2) := by
      rw [sum_block hq, mul_sum]
      apply sum_congr rfl
      intro i _
      unfold value offset
      push_cast
      ring
    _ = _ := by rw [parabola_sum]; unfold upper; rw [← ht]; ring

lemma block_upper {q : ℕ} (hq : 0 < q) (n k : ℕ) {t : ℝ} (ht : t*q = k) :
    ∑ x ∈ multiples (block n k) q, value n k x ≤
      (q:ℝ)^2 * upper t #(multiples (block n k) q) := by
  rw [block_identity hq n k t ht]
  exact sub_le_self _ (by positivity)

lemma value_total (n k : ℕ) :
    ∑ x ∈ block n k, value n k x = 4 * (k:ℝ)^3 / 3 + 2*k/3 := by
  have e := block_identity (q := 1) (by decide) n k k (by simp)
  rw [card_block (by decide : 0 < 1)] at e
  simpa [multiples, upper, offset] using e.trans (show _ = 4 * (k:ℝ)^3 / 3 + 2*k/3 by
    simp [upper, offset]
    ring)


private lemma offset_gap {n k q x c : ℕ} (hd : q ∣ x) (he : c % 2 = 0) :
    (q : ℝ)^2 ≤ ((offset n k q + (c - 1:ℝ)*q) -
      (2 * x - (2 * n + k + 1 : ℝ)))^2 := by
  have hh : 2 * (x/q) + 1 ≤ 2 * (n/q) + c + 1 ∨
      2 * (n/q) + c + 1 + 1 ≤ 2 * (x/q) := by
    generalize x / q = a
    generalize n / q = b
    omega
  have hx : (((x / q : ℕ) : ℝ) * q) = x := by exact_mod_cast Nat.div_mul_cancel hd
  unfold offset
  rcases hh with h | h
  · have ht : 2 * ((x/q:ℕ) : ℝ) + 1 ≤ 2 * ((n/q:ℕ) : ℝ) + c + 1 := by exact_mod_cast h
    apply pow_le_pow_left₀ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) q), hx]
  · have ht : 2 * ((n/q:ℕ) : ℝ) + c + 1 + 1 ≤ 2 * ((x/q:ℕ) : ℝ) := by exact_mod_cast h
    rw [← neg_sq (_ - _)]
    apply pow_le_pow_left₀ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) q), hx]

lemma block_extra {q x : ℕ} (hq : 0 < q) (n k : ℕ) {t : ℝ} (ht : t*q = k) (hd : q ∣ x) :
    let c := #(multiples (block n k) q)
    (∑ z ∈ multiples (block n k) q, value n k z) + value n k x ≤
      (q:ℝ)^2 * (upper t c + 2 * t^2 - loss c) := by
  intro c
  let a := offset n k q + (c - 1:ℝ)*q
  let b := 2 * x - (2 * n + k + 1 : ℝ)
  have hn : (q:ℝ)^2 * loss c ≤ 2 * c * a^2 + 2 * b^2 := by
    unfold loss
    split
    next he =>
      have hsq : (q:ℝ)^2 ≤ (a-b)^2 := offset_gap hd he
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) c),
        sq_nonneg ((c:ℝ)*a+b)]
    next =>
      rw [mul_zero]
      positivity
  rw [block_identity hq n k t ht]
  change (q:ℝ)^2 * upper t c - 2 * c * a^2 + 2 * ((k:ℝ)^2 - b^2) ≤ _
  linarith only [hn, congrArg (fun a : ℝ => a^2) ht]

private lemma band_mem {w : ℝ} {x c k : ℕ} (hw : w < 2 * k)
    (h₁ : -w ≤ 2 * x - 2 * (c:ℝ)) (h₂ : 2 * x - 2 * (c:ℝ) ≤ w) (hc : k ≤ c) :
    x ∈ band c k := by
  have a : c < x + k := by exact_mod_cast (show (c:ℝ) < x + k by linarith)
  have b : x < c + k := by exact_mod_cast (show (x:ℝ) < c + k by linarith)
  exact mem_Ioc.mpr (by omega)

private lemma cap_slice {w : ℝ} {c k q u e : ℕ} (hq : 0 < q) (hc : k ≤ c) (hw : w < 2*k)
    (h₁ : -w ≤ 2 * (u:ℝ) * q - 2 * c) (h₂ : 2 * ((u:ℝ) + e - 1) * q - 2 * c ≤ w) :
    e * w ^ 2 - ((e:ℝ) ^ 3 - e) * (q:ℝ)^2 / 3 -
      e * (2 * (u:ℝ) * q - 2 * c + ((e:ℝ)-1)*q)^2 ≤
    ∑ x ∈ multiples (band c k) q, cap c w x := by
  rw [← parabola_sum]
  let f := fun i : ℕ => (u+i)*q
  have sub : (range e).image f ⊆ multiples (band c k) q := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    refine mem_filter.mpr ⟨band_mem hw ?_ ?_ hc, dvd_mul_left _ _⟩
    · dsimp [f]
      push_cast
      linarith only [h₁, show (0:ℝ) ≤ i * (q:ℝ) by positivity]
    · have ht : (i:ℝ) + 1 ≤ e := by exact_mod_cast mem_range.mp hi
      dsimp [f]
      push_cast
      linarith only [h₂, mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) q)]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (f := cap c w)
    (fun _ _ _ => cap_nonneg _ _ _))
  rw [sum_image (show Set.InjOn f ↑(range e) from fun i _ j _ hij =>
    Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_right hq hij))]
  apply sum_le_sum
  intro i _
  apply le_trans _ (le_max_right _ _)
  dsimp [f]
  push_cast
  exact le_of_eq (by ring)

lemma cap_lower {w t : ℝ} {c k q j : ℕ} (hq : 0 < q) (hc : k ≤ c) (hw : w < 2*k)
    (ht : t * q = w) (hl : (j : ℝ) ≤ t) :
    (q:ℝ)^2 * lower t j ≤ ∑ x ∈ multiples (band c k) q, cap c w x := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hl' := mul_le_mul_of_nonneg_right hl hq'.le
  let a := (2*c - w)/(2*q:ℝ)
  let u := ⌊a⌋₊ + 1
  have al : (0:ℝ) ≤ a := div_nonneg (by
    linarith [show (k:ℝ) ≤ c by exact_mod_cast hc]) (by positivity)
  have e₁ : -w ≤ 2 * (u:ℝ) * q - 2*c := by
    have h : a < (u:ℝ) := by simpa [u] using Nat.lt_floor_add_one a
    linarith only [(div_lt_iff₀ (by positivity : 0 < 2*(q:ℝ))).mp h]
  have e₂ : 2 * (u:ℝ) * q - 2*c ≤ 2*q - w := by
    have h : (u:ℝ) - 1 ≤ a := by simpa [u] using Nat.floor_le al
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*(q:ℝ))).mp h]
  by_cases he : 2 * ((u:ℝ)+j) * q - 2*c ≤ w
  · refine le_trans ?_ (cap_slice (e := j + 1) hq hc hw e₁ (by push_cast; linarith))
    push_cast
    have hsq : (2 * (u:ℝ) * q - 2*c + j*q)^2 ≤ (w - j*q)^2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr e₁)]
    unfold lower
    rw [← ht] at hsq ⊢
    linarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ (j:ℝ)+1 by positivity)]
  · have ha : 2 * ((u:ℝ) + j - 1)*q - 2*c ≤ w := by linarith only [e₂, ht, hl']
    refine le_trans ?_ (cap_slice hq hc hw e₁ ha)
    have hsq : (2 * (u:ℝ) * q - 2*c + (j-1:ℝ)*q)^2 ≤ ((j+1:ℝ)*q-w)^2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr e₂) (sub_nonneg.mpr (le_of_not_ge he))]
    unfold lower
    rw [← ht] at hsq ⊢
    linarith only [mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) j)]

lemma cap_total {w : ℝ} {c k : ℕ} (hc : k ≤ c) (h₀ : 0 ≤ w) (hw : w < 2*k) :
    ∑ x ∈ band c k, cap c w x ≤ 2 * w^3 / 3 + k := by
  let j := ⌊w / 2⌋₊
  have hj : 2 * (j:ℝ) ≤ w := by
    dsimp [j]
    linarith [Nat.floor_le (by positivity : 0 ≤ w/2)]
  have hj' : w < 2 * ((j:ℝ) + 1) := by linarith only [Nat.lt_floor_add_one (w/2)]
  have jk : j < k := by exact_mod_cast (show (j:ℝ) < k by linarith)
  let f := fun i : ℕ => c-j+i
  let a := 2 * ((c-j : ℕ) : ℝ) - 2 * c
  have ha : a = -(2 * (j:ℝ)) := by
    unfold a
    rw [Nat.cast_sub (by omega : j ≤ c)]
    ring
  have hcoord (i : ℕ) : 2 * (f i : ℝ) - 2*c = a + 2 * (i:ℝ) * 1 := by
    dsimp [a, f]
    push_cast
    ring
  have hsum : ∑ i ∈ range (2*j+1), (w ^ 2 - (a + 2 * (i:ℝ) * 1)^2) =
      ∑ x ∈ band c k, cap c w x := by
    apply sum_of_injOn f (fun i _ l _ e => Nat.add_left_cancel e)
    · intro i hi
      have : i < 2*j+1 := mem_range.mp hi
      simp only [mem_coe, band, mem_Ioc, f]
      omega
    · intro x _ hn
      have h : x < c-j ∨ c+j < x := by
        by_contra! h
        exact hn ⟨x-(c-j), mem_range.mpr (by omega), by dsimp [f]; omega⟩
      unfold cap
      apply max_eq_left
      rcases h with h | h
      · have hz : (x:ℝ) + j + 1 ≤ c := by exact_mod_cast (show x + j + 1 ≤ c by omega)
        have hf : w ≤ 2 * c - 2 * (x:ℝ) := by linarith
        linarith only [pow_le_pow_left₀ h₀ hf 2]
      · have hz : (c:ℝ) + j + 1 ≤ x := by exact_mod_cast h
        have hf : w ≤ 2 * (x:ℝ) - 2 * c := by linarith
        linarith only [pow_le_pow_left₀ h₀ hf 2]
    · intro i hi
      have ht : (i:ℝ) ≤ 2*j := by
        exact_mod_cast (show i ≤ 2*j from Nat.le_of_lt_succ (mem_range.mp hi))
      unfold cap
      rw [hcoord, ha, max_eq_right]
      have h₁ : -(2 * (j:ℝ)) + 2 * i * 1 ≤ w := by linarith
      have h₂ : -w ≤ -(2 * (j:ℝ)) + 2 * i * 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) i]
      linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  rw [← hsum, parabola_sum, ha]
  have h := upper_le h₀ (Nat.cast_nonneg (α := ℝ) (2*j+1))
  unfold upper at h
  push_cast at h ⊢
  have ht : (j:ℝ) + 1 ≤ k := by exact_mod_cast jk
  linarith only [h, ht, Nat.cast_nonneg (α := ℝ) j]

def mass (s : Finset ℕ) (f : ℕ → ℝ) : ℝ := ∑ x ∈ s, f x * Real.log x

lemma cap_mass {w : ℝ} {c k : ℕ} (hk : 0 < k) (hc : k ≤ c)
    (h₀ : 0 ≤ w) (hw : w < 2*k) :
    mass (band c k) (cap c w) ≤ (2 * w^3 / 3 + k) * Real.log c := by
  let s := band c k
  let f := fun x => 2 * c - x
  have hmem (x) (hx : x ∈ s) : f x ∈ s := by
    simp only [s, band, mem_Ioc, f] at hx ⊢
    omega
  have heq (x) (hx : x ∈ s) : (f x : ℝ) = 2 * c - x := by
    obtain ⟨_, ht⟩ := mem_Ioc.mp hx
    dsimp [f]
    rw [Nat.cast_sub (by omega : x ≤ 2*c)]
    push_cast
    rfl
  have hswap : ∑ x ∈ s, cap c w x * Real.log (f x) = mass s (cap c w) := by
    have hr (x) (hx : x ∈ s) : f (f x) = x := by
      obtain ⟨_, ht⟩ := mem_Ioc.mp hx
      dsimp [f]
      omega
    refine sum_nbij' f f hmem hmem hr hr ?_
    intro x hx
    unfold cap
    rw [heq x hx, show (2 * (2 * (c:ℝ) - x) - 2 * c)^2 =
      (2 * (x:ℝ) - 2 * c)^2 by ring]
  have hc' : (1:ℝ) ≤ c := by exact_mod_cast hk.trans_le hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (cap_total hc h₀ hw) (Real.log_nonneg hc'))
  have hl (x) (hx : x ∈ s) :
      cap c w x * Real.log x + cap c w x * Real.log (f x) ≤
      2 * (cap c w x * Real.log c) := by
    have pos (z : ℕ) (hz : z ∈ s) : (0:ℝ) < z := by
      exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hz).1
    have a := pos x hx
    have b := pos (f x) (hmem x hx)
    have hxy : (x:ℝ) * f x ≤ (c:ℝ)^2 := by
      rw [heq x hx]
      linarith only [sq_nonneg ((c:ℝ)-x)]
    have h := Real.log_le_log (mul_pos a b) hxy
    rw [Real.log_mul a.ne' b.ne', Real.log_pow] at h
    push_cast at h
    linarith only [mul_le_mul_of_nonneg_left h (cap_nonneg c w x)]
  have h := sum_le_sum hl
  rw [sum_add_distrib, hswap, ← mul_sum, ← sum_mul] at h
  change mass s (cap c w) + mass s (cap c w) ≤ _ at h
  change mass s (cap c w) ≤ (∑ x ∈ s, cap c w x) * Real.log c
  linarith only [h]

lemma block_mass (n k : ℕ) :
    4 * (k:ℝ)^3 / 3 * Real.log (n+1 : ℝ) ≤ mass (block n k) (value n k) := by
  have h (x : ℕ) (hx : x ∈ block n k) : Real.log (n+1 : ℝ) ≤ Real.log x :=
    Real.log_le_log (by positivity) (by exact_mod_cast (mem_Ioc.mp hx).1)
  have hh := sum_le_sum (fun x hx =>
    mul_le_mul_of_nonneg_left (h x hx) (value_bounds hx).1)
  rw [← sum_mul, value_total] at hh
  exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
    (Real.log_nonneg (by simp))) hh

end Erdos686.Projection
