import Cubefull

/-!
# Bounding the last exponent in a powerful fixed point

Use the weight inequality to bound the largest prime whenever the last
exponent is at least five. Check that bounded case in reverse order,
accumulating an exact suffix. This also excludes every perfect power.
-/

namespace DecimalFixedPoint
namespace Tail

open OeisA67599
open Weight

def units (l : List ℕ) : ℕ := (l.map (top 2)).prod
def cost (l : List ℕ) : ℕ := (l.map (bot 2)).prod

def value (n : ℕ) (l : List ℕ) : ℕ :=
  (l.map fun p => p^(n.factorization p)).prod

def code (n : ℕ) (l : List ℕ) : ℕ :=
  (l.flatMap fun p => [p,n.factorization p]).foldl concatenateNats 0

def good (n p : ℕ) : Prop :=
  p.Prime ∧ 2 ≤ n.factorization p ∧ n.factorization p ≤ 26

theorem units_pos (l : List ℕ) : 0 < units l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons p l ih =>
    exact Nat.mul_pos ((bot_pos 2 p).trans_le (saving (.inl rfl) _)) ih

theorem cover {n : ℕ} {l r : List ℕ} (hs : l.Sublist r) (hg : ∀ p ∈ l, good n p) :
    (l.map (width n)).prod * cost r ≤ value n l * units r := by
  unfold cost units value
  induction hs with
  | slnil => simp
  | @cons l r p h ih =>
    simp only [List.map_cons, List.prod_cons]
    have ht := Nat.mul_le_mul (saving (.inl rfl) p) (ih hg)
    rw [mul_left_comm, mul_left_comm (top 2 p)] at ht
    exact ht
  | @cons_cons l r p h ih =>
    simp only [List.map_cons, List.prod_cons]
    have hp := hg p (List.mem_cons_self ..)
    have ht : width n p * bot 2 p ≤ p^(n.factorization p) * top 2 p :=
      frequent (.inl rfl) hp.1 hp.2.1
    have he := Nat.mul_le_mul ht (ih (fun q hq => hg q (List.mem_cons_of_mem p hq)))
    rw [mul_mul_mul_comm, mul_mul_mul_comm (p^(n.factorization p))] at he
    exact he

theorem too_large {n m t c : ℕ} {l r : List ℕ} (hs : l.Sublist r)
    (hg : ∀ p ∈ l, good n p) (h : t * units r ≤ m * cost r) (hc : c < t) :
    m * value n l.reverse ≠ code n l.reverse * t + c := by
  have hb : code n l.reverse < (l.map (width n)).prod := by
    simpa only [code, zero_add, one_mul, List.map_reverse, List.prod_reverse] using
      blocks_lt n l.reverse 0
  have he : value n l.reverse = value n l := by simp [value]
  rw [he]
  have ht : (l.map (width n)).prod * t ≤ m * value n l := by
    apply Nat.le_of_mul_le_mul_right _ (units_pos r)
    rw [mul_assoc, mul_assoc m]
    refine le_trans (Nat.mul_le_mul_left _ h) ?_
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (cover hs hg)
  exact ne_of_gt (lt_of_lt_of_le ((Nat.add_lt_add_left hc _).trans_le
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hb)) ht)

def block (p e : ℕ) := p * shift e + e

theorem block_lt (p e : ℕ) : block p e < shift p * shift e :=
  (concat_lt p e).trans_le (Nat.mul_le_mul_right _ (lt_shift p))

def check : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], m, _, c => m != c
  | p :: ps, m, t, c =>
    if t * units (p :: ps) ≤ m * cost (p :: ps) then true
    else check ps m t c && (List.range 25).all (fun i =>
      check ps (m * p^(i+2)) (shift p * shift (i+2) * t)
        (block p (i+2) * t + c))

theorem sound {n m t c : ℕ} {l r : List ℕ} (hs : l.Sublist r)
    (hg : ∀ p ∈ l, good n p) (hc : c < t) (ht : check r m t c = true) :
    m * value n l.reverse ≠ code n l.reverse * t + c := by
  induction hs generalizing m t c with
  | slnil => simpa [value, code, check] using ht
  | @cons l r p h ih =>
    rw [check] at ht
    split at ht
    · exact too_large (h.cons p) hg (by assumption) hc
    · rw [Bool.and_eq_true] at ht
      exact ih hg hc ht.1
  | @cons_cons l r p h ih =>
    rw [check] at ht
    split at ht
    · exact too_large (h.cons_cons p) hg (by assumption) hc
    · rw [Bool.and_eq_true] at ht
      have hp := hg p (List.mem_cons_self ..)
      have h₁ := List.all_eq_true.mp ht.2 (n.factorization p - 2) (List.mem_range.mpr (by
        have := hp.2.2; omega))
      rw [Nat.sub_add_cancel hp.2.1] at h₁
      have h₂ : block p (n.factorization p) * t + c < shift p * shift (n.factorization p) * t :=
        (Nat.add_lt_add_left hc _).trans_le (by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (block_lt p _))
      have h₃ := ih (fun q hq => hg q (List.mem_cons_of_mem p hq)) h₂ h₁
      have hv : value n (p :: l).reverse = value n l.reverse * p^(n.factorization p) := by
        simp [value]
      have hb : code n (p :: l).reverse =
          code n l.reverse * (shift p * shift (n.factorization p)) + block p (n.factorization p) := by
        simp [code, concatenateNats, block, shift]
        ring
      rw [hv, hb]
      intro he
      apply h₃
      linear_combination he

def available (q b : ℕ) : List ℕ :=
  (List.range q).filter fun p => decide (p.Prime ∧ (p = 2 → 2 ∣ b) ∧ (p = 5 → 5 ∣ b))

def accepts (q b : ℕ) : Bool :=
  check (available q b).reverse (q^b) (shift q * shift b) (block q b)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem checked : (List.range 136).all (fun q =>
    !decide q.Prime || (List.range 22).all (fun i => accepts q (i+5))) = true := by
  decide +kernel

theorem exponent_ge_five {n q : ℕ} (hn : 2 ≤ n) (ha : a n = n)
    (hf : few n 2 = 0) (hq : q ∈ n.primeFactors) (he : 5 ≤ n.factorization q) :
    q < 136 := by
  have h := Weight.exponent_bound (.inl rfl) hn ha hq (by omega)
  rw [hf, pow_zero, mul_one, show budget 2 = 2500000 from rfl] at h
  have hq2 := (Nat.prime_of_mem_primeFactors hq).two_le
  have hl : shift (n.factorization q) ≤ 10 * q^(n.factorization q - 5) := by
    let e := n.factorization q
    change shift e ≤ 10 * q^(e-5)
    by_cases h' : e < 10
    · rw [shift_digit (by unfold e; omega) h']
      exact Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
    have hu : ∀ t : ℕ, 10 ≤ t → t ≤ 2^(t-5) := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => decide
      | succ t ht ih =>
        rw [show t+1-5=t-5+1 by omega, pow_succ]
        omega
    exact (shift_le (by omega)).trans (Nat.mul_le_mul_left _
      ((hu _ (by omega)).trans (Nat.pow_le_pow_left hq2 _)))
  rw [show n.factorization q-2=n.factorization q-5+3 by omega, pow_add, ← mul_assoc] at h
  have hh := (Nat.mul_lt_mul_left (Nat.mul_pos (by decide : 0 < 10)
    (pow_pos (Nat.prime_of_mem_primeFactors hq).pos (n.factorization q-5)))).mp
      (h.trans_le (by rw [mul_comm _ 2500000]; exact Nat.mul_le_mul_left 2500000 hl) :
        _ < 10 * q^(n.factorization q-5) * 2500000)
  by_contra! h'
  have := Nat.pow_le_pow_left h' 3
  omega

theorem shift_dvd {b : ℕ} (hb : 1 ≤ b) : 10 ∣ shift b := by
  have h := (Nat.lt_digits_length_iff (b := 10) (k := 0) (by decide) b).mpr hb
  exact Nat.pow_dvd_pow 10 (show 1 ≤ (Nat.digits 10 b).length from h)

theorem suffix {n q : ℕ} {l : List ℕ} (hn : 2 ≤ n) (ha : a n = n)
    (hd : n.primeFactorsList.dedup = l ++ [q]) :
    n = value n l * q^(n.factorization q) ∧ n = (code n l * shift q + q) *
      shift (n.factorization q) + n.factorization q := by
  constructor
  · let xs := n.primeFactorsList.dedup
    have h : xs.toFinset = n.primeFactors := by
      ext p
      simp only [xs, Nat.primeFactors, List.mem_toFinset, List.mem_dedup]
    have hv := Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)
    rw [← h, List.prod_toFinset _ (show xs.Nodup from List.nodup_dedup _)] at hv
    unfold xs at hv
    simpa [hd, value] using hv
  · simp only [a, if_neg (not_lt.mpr hn), hd, Nat.primeFactorsList_count_eq, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at ha
    exact ha.symm

theorem compatible {n q : ℕ} {l : List ℕ} (hn : 2 ≤ n) (ha : a n = n)
    (hd : n.primeFactorsList.dedup = l ++ [q]) :
    l.Sublist (available q (n.factorization q)) := by
  have hsort : n.primeFactorsList.dedup.SortedLE := List.sortedLE_iff_pairwise.mpr
    ((Nat.primeFactorsList_sorted n).pairwise.sublist (List.dedup_sublist _))
  have h := (hsort.sortedLT_of_nodup (List.nodup_dedup _)).pairwise
  rw [hd, List.pairwise_append] at h
  apply Cube.ordered_sublist h.1 ((List.sortedLT_range q).pairwise.filter _)
  have hq : q ∈ n.primeFactors := by
    rw [Nat.primeFactors, List.mem_toFinset, ← List.mem_dedup, hd]
    simp
  intro p hp
  have hp' : p ∈ n.primeFactors := by
    rw [Nat.primeFactors, List.mem_toFinset, ← List.mem_dedup, hd]
    exact List.mem_append_left _ hp
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (h.2.2 _ hp q (by simp)), ?_⟩
  rw [decide_eq_true_eq]
  have hh : p ∣ 10 → p ∣ n.factorization q := by
    intro ht
    have h₁ := Nat.dvd_of_mem_primeFactors hp'
    rw [(suffix hn ha hd).2] at h₁
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right
      (ht.trans (shift_dvd (exponent_pos hn hq))) _)).mpr h₁
  exact ⟨Nat.prime_of_mem_primeFactors hp', fun h => h ▸ hh (by rw [h]; decide),
    fun h => h ▸ hh (by rw [h]; decide)⟩

theorem ruled_out {n q : ℕ} {l : List ℕ} (hn : 2 ≤ n) (ha : a n = n)
    (hd : n.primeFactorsList.dedup = l ++ [q]) (hg : ∀ p ∈ l, good n p)
    (hc : accepts q (n.factorization q) = true) : False := by
  have hs := (compatible hn ha hd).reverse
  have h := sound hs (fun p hp => hg p (List.mem_reverse.mp hp)) (block_lt q _) hc
  rw [List.reverse_reverse, mul_comm, block] at h
  apply h
  have ⟨h₁,h₂⟩ := suffix hn ha hd
  refine (h₁.symm.trans h₂).trans ?_
  ring

theorem last {n q : ℕ} {l : List ℕ} (hn : 2 ≤ n) (ha : a n = n)
    (hd : n.primeFactorsList.dedup = l ++ [q]) (hr : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p) :
    n.factorization q = 2 ∨ n.factorization q = 3 := by
  have hq : q ∈ n.primeFactors := by
    rw [Nat.primeFactors, List.mem_toFinset, ← List.mem_dedup, hd]
    simp
  have hf : few n 2 = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
    fun p hp => not_lt.mpr (hr p hp))
  have bound (p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≤ 26 := by
    have h := (repeated_bound hn ha hp (hr p hp)).2
    rwa [hf, mul_zero, add_zero] at h
  have hg : ∀ p ∈ l, good n p := by
    intro p hp
    have hm : p ∈ n.primeFactors := by
      rw [Nat.primeFactors, List.mem_toFinset, ← List.mem_dedup, hd]
      exact List.mem_append_left _ hp
    exact ⟨Nat.prime_of_mem_primeFactors hm, hr _ hm, bound _ hm⟩
  have hmin := hr q hq
  have hmax := bound q hq
  by_contra! h
  have hpr := Nat.prime_of_mem_primeFactors hq
  by_cases hb : n.factorization q = 4
  · have heq := (suffix hn ha hd).2
    obtain ⟨y,hy⟩ := dvd_mul_of_dvd_right (shift_dvd hpr.pos) (code n l)
    rw [hy, hb, shift_digit (by decide : 0 < 4) (by decide)] at heq
    have hp : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega, by omega⟩
    have hu : 4 ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mpr (hr 2 hp)
    have hq2 : q = 2 := by
      have := hpr.eq_one_or_self_of_dvd 2 (by omega)
      omega
    subst q
    exact ruled_out hn ha hd hg (by rw [hb]; decide +kernel)
  have h5 : 5 ≤ n.factorization q := by omega
  have hq' := exponent_ge_five hn ha hf hq h5
  have ht := List.all_eq_true.mp checked q (List.mem_range.mpr hq')
  simp only [decide_eq_true hpr, Bool.not_true, Bool.false_or] at ht
  have hu := List.all_eq_true.mp ht (n.factorization q-5) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel h5] at hu
  exact ruled_out hn ha hd hg hu

theorem split_factors {n : ℕ} (hn : 2 ≤ n) :
    ∃ l q, n.primeFactorsList.dedup = l ++ [q] := by
  cases h : n.primeFactorsList.dedup.reverse with
  | nil =>
    have he : n.primeFactorsList = [] := by simpa using h
    have hprod := Nat.prod_primeFactorsList (by omega : n ≠ 0)
    rw [he, List.prod_nil] at hprod
    omega
  | cons p l =>
    refine ⟨l.reverse,p,?_⟩
    simpa using congrArg List.reverse h

end Tail

open OeisA67599

/-- In a fixed point with no exponent one, the largest prime has exponent
two or three and this is also the final decimal digit. -/
theorem powerful_last {n : ℕ} (hn : 2 ≤ n) (ha : a n = n)
    (hr : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p) :
    ∃ q ∈ n.primeFactors, (∀ p ∈ n.primeFactors, p ≤ q) ∧
      (n.factorization q = 2 ∨ n.factorization q = 3) ∧ n % 10 = n.factorization q := by
  obtain ⟨l,q,hd⟩ := Tail.split_factors hn
  have hb := Tail.last hn ha hd hr
  have hsort := (Nat.primeFactorsList_sorted n).pairwise.sublist (List.dedup_sublist _)
  rw [hd, List.pairwise_append] at hsort
  have hm (p : ℕ) : p ∈ n.primeFactors ↔ p ∈ l ∨ p = q := by
    rw [Nat.primeFactors, List.mem_toFinset, ← List.mem_dedup, hd]
    simp
  refine ⟨q, (hm q).mpr (.inr rfl), ?_, hb, ?_⟩
  · intro p hp
    rcases (hm p).mp hp with hl | rfl
    · exact hsort.2.2 p hl q (by simp)
    · exact le_rfl
  · have h := (Tail.suffix hn ha hd).2
    rw [shift_digit (t := n.factorization q) (by omega) (by omega)] at h
    omega

/-- The decimal encoding fixes no nontrivial perfect power. -/
theorem no_perfect_power {x k : ℕ} (hx : 2 ≤ x) (hk : 2 ≤ k) : a (x^k) ≠ x^k := by
  intro ha
  have hn := hx.trans (Nat.le_self_pow (by omega : k ≠ 0) x)
  have he (p : ℕ) (hp : p ∈ (x^k).primeFactors) : k ≤ (x^k).factorization p := by
    have h := exponent_pos hn hp
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h ⊢
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left h)
  obtain ⟨p,hp,h⟩ := small_multiplicity hn ha
  have hk' := he p hp
  have hs := powerful_last hn ha (fun r hr => hk.trans (he r hr))
  have hk2 : k = 2 := by omega
  subst k
  obtain ⟨q,_,_,hb,hq⟩ := hs
  have hc : ∀ y : Fin 10, y.val^2 % 10 ≠ 2 ∧ y.val^2 % 10 ≠ 3 := by decide +kernel
  have hv := hc ⟨x % 10, Nat.mod_lt _ (by decide)⟩
  rw [Nat.pow_mod] at hq
  rcases hb with h₂ | h₃
  · exact hv.1 (hq.trans h₂)
  · exact hv.2 (hq.trans h₃)

end DecimalFixedPoint
