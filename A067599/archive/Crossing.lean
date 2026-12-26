import Odd

/-!
# A crossing in the list of prime powers

Read the factors from the left. Stop at the first block after which the
product read so far is at least the place value of the remaining suffix.
The preceding product M determines all the preceding digits, including
the empty prefix when M = 1.
-/

namespace DecimalFixedPoint.Counting

open OeisA67599 Tail DecimalFixedPoint.Odd

variable {n m : ℕ} {l : List ℕ}

private theorem ordered (n : ℕ) : n.primeFactorsList.dedup.Pairwise (· < ·) := by
  have h : n.primeFactorsList.dedup.SortedLE := List.sortedLE_iff_pairwise.mpr
    ((Nat.primeFactorsList_sorted n).pairwise.sublist (List.dedup_sublist _))
  exact (h.sortedLT_of_nodup (List.nodup_dedup _)).pairwise

theorem prefix_code (hn : 2 ≤ n) (ho : l.Pairwise (· < ·))
    (hl : ∀ p ∈ l, p ∈ n.primeFactors) : a (value n l) = code n l := by
  have hp (q : ℕ) (hq : q ∈ l.toFinset) := Nat.prime_of_mem_primeFactors
    (hl q (List.mem_toFinset.mp hq))
  have hv : value n l = ∏ q ∈ l.toFinset, q^n.factorization q :=
    (List.prod_toFinset _ ho.nodup).symm
  have hf (p : ℕ) : (value n l).factorization p = if p ∈ l then n.factorization p else 0 := by
    rw [hv, Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hp q hq).ne_zero)]
    have ht (q : ℕ) (hq : q ∈ l.toFinset) (hne : q ≠ p) :
        (q^n.factorization q).factorization p = 0 := by
      rw [(hp q hq).factorization_pow, Finsupp.single_eq_of_ne hne.symm]
    split
    · rename_i h
      have hp' := List.mem_toFinset.mpr h
      rw [Finset.sum_eq_single_of_mem p hp' ht, (hp p hp').factorization_pow,
        Finsupp.single_eq_same]
    · rename_i h
      exact Finset.sum_eq_zero fun q hq => ht q hq (by
        rintro rfl
        exact h (List.mem_toFinset.mp hq))
  have hd : (value n l).primeFactorsList.dedup = l := by
    apply List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => (lt_asymm h h').elim)
      (ordered _) ho
    apply (List.perm_ext_iff_of_nodup (List.nodup_dedup _) ho.nodup).mpr
    intro p
    rw [List.mem_dedup, ← Nat.mem_primeFactors_iff_mem_primeFactorsList,
      ← Nat.support_factorization, Finsupp.mem_support_iff, hf]
    by_cases h : p ∈ l
    · have := exponent_pos hn (hl p h)
      simp [h, show n.factorization p ≠ 0 by omega]
    · simp [h]
  have hm : value n l ≠ 0 := by
    rw [hv]
    exact (Finset.prod_pos fun q hq => pow_pos (hp q hq).pos _).ne'
  by_cases h : value n l < 2
  · have hv₁ : value n l = 1 := by omega
    rw [a, if_pos h]
    rw [hv₁,Nat.primeFactorsList_one] at hd
    rw [← hd]
    rfl
  have hflat : l.flatMap (fun p => [p,(value n l).factorization p]) =
      l.flatMap (fun p => [p,n.factorization p]) := by
    apply List.flatMap_congr
    intro p hp'
    rw [hf, if_pos hp']
  simp only [a, if_neg h, hd, Nat.primeFactorsList_count_eq, hflat, code]

private theorem full_value (hn : 2 ≤ n) : value n n.primeFactorsList.dedup = n := by
  have h : n.primeFactorsList.dedup.toFinset = n.primeFactors := by
    ext p
    rw [List.mem_toFinset, List.mem_dedup, Nat.mem_primeFactors_iff_mem_primeFactorsList]
  unfold value
  rw [← List.prod_toFinset _ (List.nodup_dedup _), h]
  exact (Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)).symm

private theorem space_le (hne : l ≠ [])
    (hl : ∀ p ∈ l, p ∈ n.primeFactors) : space n l ≤ 10 * code n l := by
  obtain _ | ⟨p,l⟩ := l
  · contradiction
  have hp := (Nat.prime_of_mem_primeFactors (hl p (List.mem_cons_self ..))).pos
  have h₁ : width n p ≤ 10 * block p (n.factorization p) := by
    refine (Nat.mul_le_mul_right _ (shift_le hp)).trans ?_
    rw [mul_assoc, block]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have h₂ : code n (p::l) = fill n l (block p (n.factorization p)) := by
    simp [fill, code, block, concatenateNats, shift]
  rw [h₂]
  change width n p * space n l ≤ _
  refine (Nat.mul_le_mul_right _ h₁).trans ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (fill_lower _ _ _)

private theorem locate (n m : ℕ) (l : List ℕ) (hm : m < space n l) (hn : 1 ≤ m*value n l) :
    ∃ s p r, l = s ++ p :: r ∧ m * value n s < space n (p :: r) ∧
      space n r ≤ m * value n s * p^n.factorization p := by
  induction l generalizing m with
  | nil =>
    simp only [space, value,List.map_nil,List.prod_nil,mul_one] at hm hn
    omega
  | cons p l ih =>
    by_cases h : space n l ≤ m * p^n.factorization p
    · exact ⟨[], p, l, rfl, by simpa [value] using hm, by simpa [value] using h⟩
    have ht : 1 ≤ m*p^n.factorization p * value n l := by
      rw [mul_assoc]
      exact hn
    obtain ⟨s,q,r,hl,hs,hr⟩ := ih _ (lt_of_not_ge h) ht
    refine ⟨p::s,q,r,by rw [hl];rfl,?_,?_⟩
    · simpa only [value, List.map_cons, List.prod_cons,mul_assoc] using hs
    · simpa only [value, List.map_cons, List.prod_cons,mul_assoc] using hr


private theorem prefix_split (n : ℕ) (hn : 2 ≤ n) (l : List ℕ) (hl : ∀ p ∈ l, p ∈ n.primeFactors) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ value n l = u*v^2 ∧ u * 10^l.length ≤ space n l := by
  induction l with
  | nil => exact ⟨1,1,by decide,by decide,rfl,by simp [space]⟩
  | cons p l ih =>
    obtain ⟨u,v,hu,hv,he,hs⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem p hq))
    have hp := (Nat.prime_of_mem_primeFactors (hl p (List.mem_cons_self ..))).pos
    let e := n.factorization p
    have hle : p^(e%2) * 10 ≤ width n p := by
      have h := Nat.pow_le_pow_right hp (show e%2 ≤ 1 by omega)
      rw [pow_one] at h
      have hd : 1 ≤ (Nat.digits 10 e).length :=
        (Nat.lt_digits_length_iff (b := 10) (k := 0) (by decide) e).mpr
          (exponent_pos hn (hl p (List.mem_cons_self ..)))
      exact Nat.mul_le_mul (h.trans (lt_shift p).le) (Nat.pow_le_pow_right (by decide : 0 < 10) hd)
    refine ⟨p^(e%2)*u,p^(e/2)*v,by positivity,by positivity,?_,?_⟩
    · change p^e * value n l = _
      have hpow : p^e = p^(e%2) * (p^(e/2))^2 := by
        rw [← pow_mul, ← pow_add, show e%2 + e/2*2 = e by omega]
      rw [hpow,he]
      ring
    · rw [List.length_cons,pow_succ',mul_mul_mul_comm]
      exact Nat.mul_le_mul hle hs

theorem pure_scale (n : ℕ) (l : List ℕ) : ∃ r : ℕ, space n l = 10^r := by
  induction l with
  | nil => exact ⟨0,rfl⟩
  | cons p l ih =>
    obtain ⟨r,hr⟩ := ih
    change ∃ r : ℕ, width n p * space n l = 10^r
    rw [hr, width, shift, shift, ← pow_add, ← pow_add]
    exact ⟨_,rfl⟩

/-- Digits written up to and including the crossing block. -/
def partialCode (M b p e : ℕ) : ℕ := (a M * 10^b + p) * shift e + e

/-- A factorization split which keeps both the arithmetic and decimal scales. -/
structure Crossing (D n : ℕ) where
  M : ℕ
  p : ℕ
  e : ℕ
  b : ℕ
  w : ℕ
  u : ℕ
  v : ℕ
  R : ℕ
  posU : 0 < u
  posV : 0 < v
  prime : p.Prime
  exp : 0 < e
  maxP : p < 10^b
  prefix_pos : M = 1 ∨ 0 < a M
  prod : M = u*v^2
  capacity : u*10^w ≤ 10^(2*D)
  before : M < 10^w
  after : R ≤ M*p^e
  div : M*p^e ∣ n
  digits : b ≤ w
  remaining : 10^(w-b) = shift e * R
  lower : partialCode M b p e * R ≤ n
  upper : n < (partialCode M b p e + 1)*R

/-- The ordered factorization, product, code and width used by both the counting
argument and the bounded search. -/
theorem factor_data {D : ℕ} (hn : 2 ≤ n) (ha : a n = n) (hD : n < 10^D) :
    let l := n.primeFactorsList.dedup
    l.Pairwise (· < ·) ∧ (∀ p ∈ l, p ∈ n.primeFactors) ∧
    code n l = n ∧ value n l = n ∧ space n l ≤ 10^D := by
  let l := n.primeFactorsList.dedup
  have ho := ordered n
  have hl (p : ℕ) (hp : p ∈ l) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (List.mem_dedup.mp hp)
  have hv : value n l = n := full_value hn
  have hc : code n l = n := (prefix_code hn ho hl).symm.trans ((congrArg a hv).trans ha)
  have hne : l ≠ [] := by
    intro hh
    rw [hh] at hv
    change 1 = n at hv
    omega
  have hw : space n l ≤ 10^D := by
    obtain ⟨r,hr⟩ := pure_scale n l
    have ht := (space_le hne hl).trans_lt (Nat.mul_lt_mul_of_pos_left
      (hc.trans_lt hD) (by decide : 0 < 10))
    rw [hr, ← pow_succ'] at ht
    rw [hr]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ
      ((Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp ht))
  exact ⟨ho,hl,hc,hv,hw⟩

/-- Each fixed point admits a split. The square in M = uv² accounts for
the cost of large exponents without having to encode each one separately. -/
theorem crossing_with_prefix {D : ℕ} (hn : 2 ≤ n) (ha : a n = n) (hD : n < 10^(2*D)) :
    ∃ (c : Crossing D n) (s r : List ℕ), n.primeFactorsList.dedup = s ++ c.p :: r ∧
      c.M = value n s ∧ c.e = n.factorization c.p ∧ c.b = (Nat.digits 10 c.p).length ∧
      c.R = space n r ∧
      c.u * 10^s.length * 10^c.w ≤ 10^(2*D) := by
  let l := n.primeFactorsList.dedup
  obtain ⟨ho,hl,hc,hv,hw⟩ := factor_data hn ha hD
  have hb : code n l < space n l := by
    simpa only [zero_add, one_mul, code, space] using blocks_lt n l 0
  change ∀ p ∈ l, p ∈ n.primeFactors at hl
  change code n l = n at hc
  change value n l = n at hv
  change space n l ≤ 10^(2*D) at hw
  obtain ⟨s,p,r,hs,hpre,hpost⟩ := locate n 1 l (by omega) (by omega)
  rw [one_mul] at hpre hpost
  change l.Pairwise (· < ·) at ho
  rw [hs, List.pairwise_append] at ho
  rw [hs] at hl hc hv hw
  have hmem := hl p (List.mem_append_right _ (List.mem_cons_self ..))
  have hp := Nat.prime_of_mem_primeFactors hmem
  have hms (q : ℕ) (hq : q ∈ s) := hl q (List.mem_append_left _ hq)
  have hcode := prefix_code hn ho.1 hms
  have hpos : value n s = 1 ∨ 0 < a (value n s) := by
    by_cases hem : s = []
    · left; rw [hem]; rfl
    right
    rw [hcode]
    have hle := space_le hem hms
    have := space_pos n s
    omega
  obtain ⟨u,v,hu,hv',hprod,hu'⟩ := prefix_split n hn s hms
  obtain ⟨t,ht⟩ := pure_scale n r
  let e := n.factorization p
  let b := (Nat.digits 10 p).length
  let w := b + ((Nat.digits 10 e).length + t)
  have hsuf : space n (p::r) = 10^w := by
    change width n p * space n r = _
    rw [ht, width, shift, shift, mul_assoc, ← pow_add, ← pow_add]
  have hcap : space n s * space n (p::r) ≤ 10^(2*D) := by
    simpa only [space,List.map_append,List.prod_append] using hw
  have heq : n = fill n r (partialCode (value n s) b p e) := by
    refine hc.symm.trans ?_
    rw [partialCode,hcode]
    simp only [code,fill,b,e,List.flatMap_append,List.flatMap_cons,List.foldl_append,
      List.foldl_cons,List.foldl_nil,concatenateNats,shift]
  have cap : u * 10^s.length * 10^w ≤ 10^(2*D) := by
    rw [← hsuf]
    exact (Nat.mul_le_mul_right _ hu').trans hcap
  have cap' : u*10^w ≤ 10^(2*D) :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))).trans cap
  refine ⟨⟨value n s,p,e,b,w,u,v,space n r,hu,hv',hp,exponent_pos hn hmem,lt_shift p,
    hpos,hprod,cap',hpre.trans_eq hsuf,hpost,?_,?_,?_,?_,?_⟩,s,r,hs,rfl,rfl,rfl,rfl,cap⟩
  · refine ⟨value n r,?_⟩
    simpa only [value,List.map_append,List.prod_append,List.map_cons,List.prod_cons,
      mul_assoc] using hv.symm
  · exact Nat.le_add_right _ _
  · rw [ht,show w-b = (Nat.digits 10 e).length + t by unfold w;omega,pow_add]
    rfl
  · exact (fill_lower _ _ _).trans_eq heq.symm
  · exact heq.trans_lt (blocks_lt n r _)

theorem crossing_exists {D : ℕ} (hn : 2 ≤ n) (ha : a n = n) (hD : n < 10^(2*D)) :
    Nonempty (Crossing D n) := by
  obtain ⟨c,_⟩ := crossing_with_prefix hn ha hD
  exact ⟨c⟩

end DecimalFixedPoint.Counting
