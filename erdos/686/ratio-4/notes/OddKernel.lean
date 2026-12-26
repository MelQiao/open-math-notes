import Erdos686.OddReduce
import Erdos686.OddLeading

/-!
# Simultaneous cancellation in all k columns

Multiply the reduced power by a polynomial of degree < N.
An integral kernel vector kills the last w rows below index N
and the first nonzero multiplier coefficient prevents total cancellation.
-/

noncomputable section
open Finset Polynomial
namespace Erdos686.OddLength

private def weight {N : ℕ} (b : Fin N → ℤ) : ℤ[X] := ∑ t, C (b t) * X^t.val

private lemma weight_coeff {N : ℕ} (b : Fin N → ℤ) (p : ℤ[X]) (i : ℕ) :
    (weight b * p).coeff i = ∑ t : Fin N, (X^t.val * p).coeff i * b t := by
  rw [weight, sum_mul, finsetSum_coeff]
  apply sum_congr rfl
  intro t _
  rw [mul_assoc, coeff_C_mul, mul_comm]

private lemma weight_ne {N : ℕ} {b : Fin N → ℤ} (hb : b ≠ 0)
    {p : ℤ[X]} (hp : p.coeff 0 ≠ 0) : ∃ i < N, (weight b * p).coeff i ≠ 0 := by
  let s : Finset (Fin N) := {i | b i ≠ 0}
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let i := s.min' hs
  have hi : b i ≠ 0 := (mem_filter.mp (min'_mem s hs)).2
  refine ⟨i.val,i.isLt,?_⟩
  rw [weight_coeff, sum_eq_single_of_mem i (mem_univ i)]
  · rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
    exact mul_ne_zero hp hi
  · intro t _ ht
    by_cases he : b t = 0
    · rw [he, mul_zero]
    have h : i ≤ t := min'_le s t (mem_filter.mpr ⟨mem_univ _, he⟩)
    have h' : i.val < t.val := show i < t from lt_of_le_of_ne h ht.symm
    rw [coeff_X_pow_mul', if_neg (not_le.mpr h'), zero_mul]

private lemma shift_bound {N B : ℕ} {p : ℤ[X]} (hp : Bounded N B p)
    (t : Fin N) (i : ℕ) (hi : i < N) :
    |(X^t.val * p).coeff i| ≤ (B:ℤ) := by
  rw [coeff_X_pow_mul']
  split
  · exact hp _ (by omega)
  · simp

def combined (N B : ℕ) := N * (B * (N*B)^N)

private lemma weight_bound {N B : ℕ} {p : ℤ[X]} (hp : Bounded N B p)
    {b : Fin N → ℤ} (hb : ∀ t, |b t| ≤ (↑(N*B):ℤ)^N) :
    Bounded N (combined N B) (weight b * p) := by
  intro i hi
  rw [weight_coeff]
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _ : Fin N, (B:ℤ) * (↑(N*B):ℤ)^N := by
      apply sum_le_sum
      intro t _
      rw [abs_mul]
      exact mul_le_mul (shift_bound hp t i hi) (hb t) (by positivity) (by positivity)
    _ = _ := by simp [combined]

private lemma eliminate {k N B w : ℕ} (hk : 0 < k) (hB : 0 < B)
    (hw : 0 < w) (hd : w*k < N) (c : ℕ → ℤ[X]) (hc : ∀ j < k, Bounded N B (c j)) :
    ∃ b : Fin N → ℤ, b ≠ 0 ∧ (∀ t, |b t| ≤ (↑(N*B):ℤ)^N) ∧
      ∀ i < N, N-w ≤ i → ∀ j < k, (weight b * c j).coeff i = 0 := by
  have hle : w ≤ N := (Nat.le_mul_of_pos_right w hk).trans hd.le
  let M : Fin w × Fin k → Fin N → ℤ :=
    fun r t => (X^t.val * c r.2.val).coeff (N-w+r.1.val)
  have hM (r : Fin w × Fin k) (t : Fin N) : |M r t| ≤ (B:ℤ) :=
    shift_bound (hc _ r.2.isLt) t _ (by omega)
  obtain ⟨b,hb,hz,hb'⟩ := small_kernel M hB hM
    (by simpa only [Fintype.card_prod, Fintype.card_fin] using Nat.mul_pos hw hk)
    (by simpa using hd)
  rw [Fintype.card_fin] at hb'
  refine ⟨b,hb,hb',?_⟩
  intro i hi hi' j hj
  have h := hz (⟨i-(N-w), by omega⟩, ⟨j,hj⟩)
  dsimp only [M] at h
  rw [Nat.add_sub_of_le hi'] at h
  rw [weight_coeff]
  exact h

private lemma tail_dvd {x Q : ℤ} (hq : Q ∣ x) (N : ℕ) (p : ℤ[X]) :
    Q^N ∣ p.eval x - ∑ i ∈ range N, p.coeff i * x^i := by
  rw [eval_eq_sum_range' (by omega : p.natDegree < N + (p.natDegree + 1)),
    sum_range_add, add_sub_cancel_left]
  apply dvd_sum
  intro i _
  exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd hq N).trans
    (pow_dvd_pow _ (Nat.le_add_right N i))) _

private def array {N : ℕ} (k : ℕ) (b : Fin N → ℤ) (c : ℕ → ℤ[X]) (i : ℕ) (j : Fin k) :=
  (weight b * c j.val).coeff i

private lemma array_dvd {x y Q k N : ℕ} (hq : (Q:ℤ) ∣ (x:ℤ)) (hu : (Q:ℤ) ∣ (U k).eval y)
    (b : Fin N → ℤ) (c : ℕ → ℤ[X])
    (he : ∑ j ∈ range k, (c j).eval (x:ℤ) * (y:ℤ)^j = ((U k).eval (y:ℤ))^N) :
    (Q:ℤ)^N ∣ value (array k b c) N x y := by
  have hm : (Q:ℤ)^N ∣ ∑ j : Fin k, (weight b * c j.val).eval (x:ℤ) * (y:ℤ)^j.val := by
    simp only [eval_mul, mul_assoc, ← mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun j => (c j).eval (x:ℤ) * (y:ℤ)^j), he]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hu N) _
  apply (dvd_sub_right hm).mp
  rw [value, ← sum_sub_distrib]
  apply dvd_sum
  intro j _
  simp only [array, ← sum_mul, ← sub_mul]
  exact dvd_mul_of_dvd_left (tail_dvd hq N _) _

def height (k N : ℕ) := combined N (coeffBound k N)

lemma height_pos {k N : ℕ} (hN : 0 < N) : 0 < height k N := by
  have := coeffBound_pos k N
  unfold height combined
  positivity

lemma denominator_le {k s N x y Q : ℕ} {a : ℝ} (hk : 3 ≤ k) (ho : Odd k)
    (hd : (s+k)*k < N) (he : (F k).eval (y:ℤ) = 4 * (F k).eval (x:ℤ))
    (hq : (Q:ℤ) ∣ (x:ℤ)) (hu : (Q:ℤ) ∣ (U k).eval y)
    (hx : safe k N (height k N) < x) (hy : y ≤ 2*x) (ha : |a| ≤ 2) (he' : a^k = 4)
    (h : x * |(y:ℝ)/x-a| ≤ k) :
    Q^N ≤ size k N (height k N) * x^(N-s) := by
  have hp : 0 < k := by omega
  have hN : 0 < N := by omega
  have hx' : 1 ≤ x := by omega
  have hle : s+k ≤ N := (Nat.le_mul_of_pos_right (s+k) hp).trans hd.le
  have hy' : |(y:ℝ)/x| ≤ 2 := by
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ y/x), div_le_iff₀ (by positivity)]
    exact_mod_cast hy
  obtain ⟨c,hc,hb,hval⟩ := reduced_power hp ho he N
  obtain ⟨b,hn,hb',hz⟩ := eliminate hp (coeffBound_pos _ _) (by omega) hd c hb
  let W := array k b c
  have hB (i) (hi : i < N) (j : Fin k) : |W i j| ≤ (height k N : ℤ) :=
    weight_bound (hb _ j.isLt) hb' _ hi
  have ht (i) (hi : i < N) (j : Fin k) (hne : W i j ≠ 0) : i+j.val ≤ N-s := by
    have hlt : i < N-(s+k) := lt_of_not_ge (fun hij => hne (hz i hi hij _ j.isLt))
    omega
  obtain ⟨r,hr,hr'⟩ := weight_ne hn hc
  have hn' := value_ne hk ho hN (height_pos hN) hx hy' ha he' h W hB
    ⟨r,hr,⟨0,hp⟩,hr'⟩
  have hv : (Q:ℤ)^N ∣ |value W N x y| := (dvd_abs _ _).mpr (array_dvd hq hu b c hval)
  have hl := Int.le_of_dvd (abs_pos.mpr hn') hv
  exact_mod_cast hl.trans (value_bound hx' hy W hB ht)

end Erdos686.OddLength
