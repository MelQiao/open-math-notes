import FormalConjectures.OEIS.«245211»

/-!
# Squarefree fixed points of OEIS A245211

The single-cycle reduction is due to Liu (Zenodo 22882458). See also the
odd prime-power case by Denyven (open-math-agents PR 7273) and the modulus
five proposal by JinhyeokYun (PR 113166). Here we follow shifted
residues over a full turn of the cycle modulo general primes.
-/

open Finset

namespace OeisA245211

open ArithmeticFunction in
theorem squarefree_product {n : ℕ} (hs : Squarefree n) (h : a n = n) :
    (∏ p ∈ n.primeFactors, (2 * p + 1)) =
      (2 ^ n.primeFactors.card + 1) * ∏ p ∈ n.primeFactors, p := by
  have hp (p : ℕ) (hp : p ∈ n.primeFactors) : sigma 0 p = 2 := by
    simpa using sigma_zero_apply_prime_pow (i := 1) (Nat.prime_of_mem_primeFactors hp)
  have hc : n.divisors.card = 2 ^ n.primeFactors.card := by
    rw [← sigma_zero_apply, ← isMultiplicative_sigma.prod_primeFactors hs,
      prod_congr rfl hp, prod_const]
  have hm := isMultiplicative_id.pmul (isMultiplicative_sigma (k := 0))
  have hf := hm.prodPrimeFactors_add_of_squarefree isMultiplicative_zeta hs
  rw [prodPrimeFactors_apply hs.ne_zero, mul_zeta_apply] at hf
  calc
    _ = ∑ d ∈ n.divisors, ArithmeticFunction.id.pmul (sigma 0) d := by
      rw [← hf]
      refine prod_congr rfl fun p hpn => ?_
      rw [ArithmeticFunction.add_apply, pmul_apply, id_apply, hp p hpn,
        zeta_apply_ne (Nat.prime_of_mem_primeFactors hpn).ne_zero, mul_comm p]
    _ = n * n.divisors.card + a n := by
      rw [← Nat.cons_self_properDivisors hs.ne_zero, sum_cons]
      simp only [pmul_apply, id_apply, sigma_zero_apply, Nat.cons_self_properDivisors hs.ne_zero, a]
    _ = _ := by
      rw [Nat.prod_primeFactors_of_squarefree hs, h, hc, add_mul, one_mul, mul_comm n]

variable {s : Finset ℕ}

private lemma lower (hp : ∀ p ∈ s, Nat.Prime p) (hs : s.Nonempty) :
    2 ^ s.card * (∏ p ∈ s, p) < ∏ p ∈ s, (2 * p + 1) := by
  rw [← prod_const, ← prod_mul_distrib]
  exact prod_lt_prod_of_nonempty (fun p h => Nat.mul_pos (by decide) (hp p h).pos)
    (fun _ _ => Nat.lt_succ_self _) hs

-- A proper closed subset would give an integer strictly between
-- 2^|t| and 2^|t| + 1 after dividing its two products.
private lemma closed (hp : ∀ p ∈ s, Nat.Prime p)
    (he : (∏ p ∈ s, (2 * p + 1)) = (2 ^ s.card + 1) * ∏ p ∈ s, p)
    {t : Finset ℕ} (ht : t ⊆ s) (ht' : t.Nonempty)
    (hd : ∀ p ∈ t, ∃ q ∈ t, p ∣ 2 * q + 1) : t = s := by
  by_contra hne
  have hU : (s \ t).Nonempty := sdiff_nonempty.mpr (fun h => hne (Subset.antisymm ht h))
  have hv : (∏ p ∈ t, p) ∣ ∏ p ∈ t, (2 * p + 1) := by
    refine prod_primes_dvd _ (fun p h => (hp p (ht h)).prime) (fun p h => ?_)
    obtain ⟨q,hq,hdq⟩ := hd p h
    exact hdq.trans (dvd_prod_of_mem (fun x => 2 * x + 1) hq)
  obtain ⟨b, hb⟩ := hv
  have hpos : 0 < ∏ p ∈ t, p := prod_pos (fun p h => (hp p (ht h)).pos)
  have hl := lower (s := t) (fun p h => hp p (ht h)) ht'
  rw [hb, mul_comm _ b] at hl
  have hb' : 2 ^ t.card + 1 ≤ b := (Nat.mul_lt_mul_right hpos).mp hl
  have hu := lower (s := s \ t) (fun p h => hp p (mem_sdiff.mp h).1) hU
  rw [← prod_sdiff ht, ← prod_sdiff ht (f := fun p => p), hb,
    ← card_sdiff_add_card_eq_card ht, pow_add] at he
  have hb0 : 0 < b := lt_of_lt_of_le (Nat.succ_pos _) hb'
  have hB : 2 ^ (s \ t).card * 2 ^ t.card + 1 ≤ 2 ^ (s \ t).card * b := by
    have hm := Nat.mul_le_mul_left (2 ^ (s \ t).card) hb'
    rw [mul_add, mul_one] at hm
    have : 0 < 2 ^ (s \ t).card := by positivity
    omega
  have hL := Nat.mul_le_mul_right ((∏ p ∈ s \ t, p) * ∏ p ∈ t, p) hB
  rw [← he] at hL
  have hR := Nat.mul_lt_mul_of_pos_right hu (Nat.mul_pos hpos hb0)
  exact (not_le_of_gt hR) (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hL)

private lemma single_cycle (hp : ∀ p ∈ s, Nat.Prime p)
    (he : (∏ p ∈ s, (2 * p + 1)) = (2 ^ s.card + 1) * ∏ p ∈ s, p)
    (hs : s.Nonempty) :
    ∃ f c : ℕ → ℕ, Set.BijOn f s s ∧
      (∀ p ∈ s, 2 * f p + 1 = p * c p) ∧ (∏ p ∈ s, c p) = 2 ^ s.card + 1 ∧
      (∀ t : Finset ℕ, t ⊆ s → t.Nonempty → (∀ p ∈ t, f p ∈ t) → t = s) := by
  have h : ∀ p ∈ s, ∃ q ∈ s, p ∣ 2 * q + 1 := by
    intro p h
    apply ((hp p h).prime.dvd_finsetProd_iff (fun q => 2 * q + 1)).mp
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun x => x) h) _
  choose! f hf hd using h
  have hcl (t : Finset ℕ) (ht : t ⊆ s) (ht' : t.Nonempty) (hh : ∀ p ∈ t, f p ∈ t) : t = s :=
    closed hp he ht ht' (fun p h => ⟨f p, hh p h, hd p (ht h)⟩)
  have hi : s.image f ⊆ s := image_subset_iff.mpr hf
  have him : s.image f = s :=
    hcl _ hi (hs.image f) (fun p h => mem_image_of_mem _ (hi h))
  have hm : Set.MapsTo f s s := fun _ => hf _
  have hsur : Set.SurjOn f s s := by
    intro p h
    exact mem_image.mp (him.symm ▸ (show p ∈ s from h) : p ∈ s.image f)
  have hinj := injOn_of_surjOn_of_card_le f hm hsur le_rfl
  let c p := (2 * f p + 1) / p
  have hfc : ∀ p ∈ s, 2 * f p + 1 = p * c p := fun p h => (Nat.mul_div_cancel' (hd p h)).symm
  refine ⟨f,c,⟨hm,hinj,hsur⟩, hfc, ?_, hcl⟩
  have he' : (∏ p ∈ s, p) * (∏ p ∈ s, c p) = (∏ p ∈ s, p) * (2 ^ s.card + 1) := by
    rw [← prod_mul_distrib, mul_comm _ (2 ^ s.card + 1), ← he]
    exact prod_nbij f hf hinj hsur fun p h => (hfc p h).symm
  exact Nat.eq_of_mul_eq_mul_left (prod_pos fun p h => (hp p h).pos) he'

private lemma prime_bound (hp : ∀ p ∈ s, Nat.Prime p)
    (he : (∏ p ∈ s, (2 * p + 1)) = (2 ^ s.card + 1) * ∏ p ∈ s, p)
    (hs : 3 ≤ s.card) (p : ℕ) (h : p ∈ s) : 2 ^ (s.card - 1) < p := by
  let t := s.erase p
  have hc : s.card = t.card + 1 := (card_erase_add_one h).symm
  have ht : t.Nonempty := card_pos.mp (by omega)
  have hl := lower (s := t) (fun q hq => hp q (mem_of_mem_erase hq)) ht
  have hg : 0 < ∏ q ∈ t, q := prod_pos fun q hq => (hp q (mem_of_mem_erase hq)).pos
  rw [← mul_prod_erase s _ h, ← mul_prod_erase s (fun q => q) h, hc, pow_succ] at he
  have he' := Nat.mul_lt_mul_of_pos_left hl (show 0 < 2 * p + 1 by omega)
  rw [he] at he'
  have hv : 2 ^ t.card < p := by
    apply (Nat.mul_lt_mul_right hg).mp
    nlinarith only [he']
  rwa [hc, Nat.add_sub_cancel]

private lemma large (hp : ∀ p ∈ s, Nat.Prime p)
    (he : (∏ p ∈ s, (2 * p + 1)) = (2 ^ s.card + 1) * ∏ p ∈ s, p)
    (hs : 3 ≤ s.card) (p : ℕ) (h : p ∈ s) : s.card < p := by
  have : s.card - 1 < 2 ^ (s.card - 1) := Nat.lt_two_pow_self
  have := prime_bound hp he hs p h
  omega

-- The first return of every vertex has length exactly the size of the set.
private lemma return_time {f : ℕ → ℕ} (hf : Set.BijOn f s s)
    (hc : ∀ t : Finset ℕ, t ⊆ s → t.Nonempty → (∀ p ∈ t, f p ∈ t) → t = s)
    {x : ℕ} (hx : x ∈ s) :
    f^[s.card] x = x ∧ ∀ i : ℕ, 0 < i → i < s.card → f^[i] x ≠ x := by
  have low (i : ℕ) (hi : 0 < i) (he : f^[i] x = x) : s.card ≤ i := by
    let t := (range i).image (fun j => f^[j] x)
    have ht : t ⊆ s := image_subset_iff.mpr fun j _ => hf.mapsTo.iterate j hx
    have eq : t = s := by
      refine hc t ht ⟨x,mem_image.mpr ⟨0,mem_range.mpr hi,rfl⟩⟩ ?_
      intro p hp
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
      have := mem_range.mp hj
      rw [← Function.iterate_succ_apply' f j x]
      by_cases h : j.succ = i
      · rw [h,he]
        exact mem_image.mpr ⟨0,mem_range.mpr hi,rfl⟩
      exact mem_image.mpr ⟨j+1,mem_range.mpr (by omega),rfl⟩
    exact eq ▸ (show t.card ≤ i from card_image_le.trans (card_range _).le)
  refine ⟨?_,fun i hi hi' h => hi'.not_ge (low i hi h)⟩
  have maps : Set.MapsTo (fun i => f^[i] x) (range (s.card+1)) s :=
    fun i _ => hf.mapsTo.iterate i hx
  obtain ⟨i,hi,j,hj,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show s.card < (range (s.card+1)).card by simp) maps
  have ret (u v : ℕ) (hu : u < v) (hv : v < s.card+1)
      (h : f^[u] x = f^[v] x) : f^[s.card] x = x := by
    have he' : f^[v-u] x = x := by
      apply hf.injOn.iterate hf.mapsTo u (hf.mapsTo.iterate (v-u) hx) hx
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hu.le,h]
    have := low (v-u) (by omega) he'
    rwa [show s.card = v-u by omega]
  rcases lt_or_gt_of_ne hne with h | h
  · exact ret i j h (mem_range.mp hj) he
  · exact ret j i h (mem_range.mp hi) he.symm

-- Iterate past one label and then through ordinary edges modulo l.
private lemma advance {l : ℕ} {f c : ℕ → ℕ} (hf : Set.MapsTo f s s)
    (he : ∀ p ∈ s, 2 * f p + 1 = p * c p) {x : ℕ} (hx : x ∈ s)
    {i : ℕ} (hi : 0 < i) (ho : ∀ j, 0 < j → j < i → (c (f^[j] x) : ZMod l) = 1) :
    (2 : ZMod l)^i * ((f^[i] x : ZMod l) + 1) = (x : ZMod l) * c x + 1 := by
  have step (p) (hp : p ∈ s) :
      2 * ((f p : ZMod l) + 1) = (p : ZMod l) * c p + 1 := by
    have h := congrArg (Nat.cast : ℕ → ZMod l) (he p hp)
    push_cast at h
    linear_combination h
  induction i,hi using Nat.le_induction with
  | base => simpa using step _ hx
  | succ i hi ih =>
    rw [Function.iterate_succ_apply', pow_succ,mul_assoc,step _ (hf.iterate i hx),
      ho _ hi (Nat.lt_succ_self _),mul_one]
    exact ih (fun j h h' => ho j h (by omega))

-- The exceptional label cannot occupy a single edge, even when 2 is not
-- a primitive root. In that case a whole turn forces a power of 2 at x.
private lemma two_labels {l : ℕ} (hl : l.Prime) (hl2 : 2 < l) (hlk : l - 1 ≤ s.card)
    {f c : ℕ → ℕ} (hf : Set.BijOn f s s)
    (he : ∀ p ∈ s, 2 * f p + 1 = p * c p)
    (hm : (∏ p ∈ s, c p) = 2 ^ s.card + 1)
    (hc : ∀ t : Finset ℕ, t ⊆ s → t.Nonempty → (∀ p ∈ t, f p ∈ t) → t = s)
    (hz : ∀ p ∈ s, (p : ZMod l) ≠ 0) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ (c x : ZMod l) ≠ 1 ∧ (c y : ZMod l) ≠ 1 := by
  let : Fact l.Prime := ⟨hl⟩
  have h2 : (2 : ZMod l) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 l).mp h)
    omega
  have hprod : (∏ p ∈ s, (c p : ZMod l)) = 2 ^ s.card + 1 := by
    rw [← Nat.cast_prod,hm]
    push_cast
    rfl
  obtain ⟨x,hx,hx'⟩ : ∃ x ∈ s, (c x : ZMod l) ≠ 1 := by
    by_contra! h
    rw [prod_eq_one h] at hprod
    exact pow_ne_zero s.card h2 (by linear_combination -hprod)
  by_contra! h
  have hall (p) (hp : p ∈ s) (hne : p ≠ x) : (c p : ZMod l) = 1 :=
    h x hx p hp (Ne.symm hne) hx'
  have hcx : (c x : ZMod l) = 2 ^ s.card + 1 := by
    have hrest : (∏ p ∈ s.erase x, (c p : ZMod l)) = 1 :=
      prod_eq_one fun p hp => hall p (mem_of_mem_erase hp) (mem_erase.mp hp).1
    rwa [← mul_prod_erase _ _ hx,hrest,mul_one] at hprod
  obtain ⟨hback,hshort⟩ := return_time hf hc hx
  have path (i : ℕ) (hi : 0 < i) (hi' : i ≤ s.card) :=
    advance (l := l) hf.mapsTo he hx hi (fun j hj hj' =>
      hall _ (hf.mapsTo.iterate j hx) (hshort j hj (hj'.trans_le hi')))
  have hend := path s.card (by omega) le_rfl
  rw [hback,hcx] at hend
  have hxval : (x : ZMod l) + 1 = 2 ^ s.card := by linear_combination -hend
  let i := (2*s.card - 1) % (l-1) + 1
  have hi : 0 < i := Nat.succ_pos _
  have hi' : i ≤ l-1 := Nat.mod_lt _ (by omega)
  have hp := path i hi (hi'.trans hlk)
  rw [hcx] at hp
  have hpow : (2 : ZMod l) ^ (2*s.card) = 2^i := by
    have hsum : 2*s.card = i + (l-1) * ((2*s.card-1)/(l-1)) := by
      have := Nat.mod_add_div (2*s.card-1) (l-1)
      unfold i
      omega
    rw [hsum,pow_add,pow_mul,ZMod.pow_card_sub_one_eq_one h2,one_pow,mul_one]
  apply hz _ (hf.mapsTo.iterate i hx)
  apply mul_left_cancel₀ (pow_ne_zero i h2)
  rw [mul_zero]
  rw [two_mul,pow_add] at hpow
  linear_combination hp + (2^s.card + 1) * hxval + hpow

private lemma mod_nine {k : ℕ} (ho : Odd k) (hk : ¬ 3 ∣ k) :
    3 ∣ 2^k+1 ∧ ¬ 9 ∣ 2^k+1 := by
  have he : k % 6 = 1 ∨ k % 6 = 5 := by
    rw [Nat.odd_iff] at ho
    rw [Nat.dvd_iff_mod_eq_zero] at hk
    omega
  have hx : 2^k % 9 = 2^(k%6) % 9 := by
    nth_rw 1 [← Nat.mod_add_div k 6]
    rw [pow_add,pow_mul,Nat.mul_mod, Nat.pow_mod (2 ^ 6), show 2 ^ 6 % 9 = 1 by decide,
      one_pow]
    simp
  rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero]
  rcases he with h|h <;> rw [h] at hx <;> norm_num at hx <;> omega

-- A prime newly appearing in 2^(m*l^j)+1 has l dividing its predecessor.
private lemma prime_residue {m l j r : ℕ} (hl : l.Prime) (hr : r.Prime)
    (hodd : Odd l) (hd : r ∣ 2^(m*l^j)+1)
    (hm : r ∣ 2^m+1 → (r : ZMod l) = 1) : (r : ZMod l) = 1 := by
  let : Fact r.Prime := ⟨hr⟩
  let z := -(2 : ZMod r)^m
  have hz : z^(l^j) = 1 := by
    have ht := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at ht
    rw [pow_mul] at ht
    unfold z
    rw [(hodd.pow).neg_pow]
    exact neg_eq_of_add_eq_zero_right ht
  by_cases h : z = 1
  · apply hm
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    unfold z at h
    linear_combination -h
  have hne : z ≠ 0 := by
    intro hh
    rw [hh,zero_pow (pow_ne_zero j hl.ne_zero)] at hz
    exact zero_ne_one hz
  obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow hl).mp (orderOf_dvd_of_pow_eq_one hz)
  have hbp : b ≠ 0 := by
    intro hb0
    rw [hb0,pow_zero] at hb
    exact h (orderOf_eq_one_iff.mp hb)
  have hdiv : l ∣ r - 1 := dvd_trans (show l ∣ orderOf z by rw [hb]; exact dvd_pow_self _ hbp)
    (ZMod.orderOf_dvd_card_sub_one hne)
  obtain ⟨u,hu⟩ := hdiv
  have ht : r = l*u+1 := by have := hr.pos; omega
  simp [ht]

/-- A squarefree exclusion that persists when the number of prime factors is
multiplied by powers of the prime modulus. -/
theorem squarefree_lift {n m l j : ℕ} (hs : Squarefree n) (hl : l.Prime) (hl3 : 3 < l)
    (hm : Odd m) (hm3 : ¬ 3 ∣ m)
    (hbase : ∀ r : ℕ, r.Prime → r ≠ 3 → r ∣ 2^m+1 → (r : ZMod l) = 1)
    (hk : n.primeFactors.card = m*l^j) (hlk : l ≤ n.primeFactors.card) :
    a n ≠ n := by
  intro ha
  let : Fact l.Prime := ⟨hl⟩
  have hp (p : ℕ) (h : p ∈ n.primeFactors) := Nat.prime_of_mem_primeFactors h
  have ho := hl.odd_of_ne_two (by omega)
  have ht : Nat.Prime 3 := by decide
  have hk3 : ¬3 ∣ m*l^j := by
    intro h
    rcases ht.dvd_mul.mp h with h|h
    · exact hm3 h
    have hne := (Nat.prime_dvd_prime_iff_eq ht hl).mp (ht.dvd_of_dvd_pow h)
    omega
  obtain ⟨_,h9⟩ := mod_nine (hm.mul ho.pow) hk3
  have hc : ∀ d : ℕ, d ∣ 2^(m*l^j)+1 → ¬3 ∣ d → (d : ZMod l) = 1 := by
    intro d
    induction d using Nat.recOnMul with
    | zero => simp
    | one => simp
    | prime p h =>
      intro hd hp3
      apply prime_residue hl h ho hd
      exact hbase p h (fun he => hp3 (by rw [he]))
    | mul u v hu hv =>
      intro hd hne
      have h₁ := dvd_mul_right u v
      have h₂ := dvd_mul_left v u
      rw [Nat.cast_mul,hu (h₁.trans hd) (fun h => hne (h.trans h₁)),
        hv (h₂.trans hd) (fun h => hne (h.trans h₂)), mul_one]
  have he := squarefree_product hs ha
  have hk' : 3 ≤ n.primeFactors.card := by omega
  obtain ⟨f,c,hf,heq,hm',hcl⟩ := single_cycle hp he (card_pos.mp (by omega))
  have hz (p) (h : p ∈ n.primeFactors) : (p : ZMod l) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq hl (hp p h)]
    exact (hlk.trans_lt (large hp he hk' p h)).ne
  obtain ⟨x,hx,y,hy,hxy,hcx,hcy⟩ := two_labels hl (by omega) (by omega) hf heq hm' hcl hz
  rw [hk] at hm'
  rw [← hm'] at hc h9
  have hx3 : 3 ∣ c x := Classical.byContradiction fun h => hcx (hc _ (dvd_prod_of_mem c hx) h)
  have hy3 : 3 ∣ c y := Classical.byContradiction fun h => hcy (hc _ (dvd_prod_of_mem c hy) h)
  apply h9
  rw [← mul_prod_erase _ _ hx]
  exact mul_dvd_mul hx3 (hy3.trans (dvd_prod_of_mem c (mem_erase.mpr ⟨hxy.symm,hy⟩)))

/-- This excludes a prime count of 13 times any power of 5 or 7. -/
theorem squarefree_thirteen {n j l : ℕ} (hs : Squarefree n) (h : l = 5 ∨ l = 7)
    (hk : n.primeFactors.card = 13*l^j) : a n ≠ n := by
  have hl : Nat.Prime l := by rcases h with rfl | rfl <;> decide
  have hl3 : 3 < l := by omega
  have hlt : l ≤ n.primeFactors.card := by
    rw [hk]
    have hpos := pow_pos hl.pos j
    omega
  refine squarefree_lift hs hl hl3 (by decide : Odd 13) (by decide) ?_ hk hlt
  intro r hr hn hd
  rw [show 2^13+1 = 3*2731 by decide] at hd
  rcases hr.dvd_mul.mp hd with h3|h2731
  · exact (hn ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h3)).elim
  have hq : Nat.Prime 2731 := by norm_num
  rw [(Nat.prime_dvd_prime_iff_eq hr hq).mp h2731]
  rcases h with rfl|rfl <;> decide

-- Splitting off one prime from a product leaves a label on exactly one edge.
private lemma take_prime {c : ℕ → ℕ} {u M : ℕ} (hu : u.Prime)
    (h : (∏ p ∈ s, c p) = u * M) :
    ∃ x ∈ s, ∃ b : ℕ → ℕ, (∏ p ∈ s, b p) = M ∧
      ∀ p ∈ s, c p = (if p = x then u else 1) * b p := by
  obtain ⟨x, hx, r, hr⟩ := (hu.prime.dvd_finsetProd_iff c).mp
    (show u ∣ ∏ p ∈ s, c p by rw [h]; exact dvd_mul_right ..)
  let b (p : ℕ) := if p = x then r else c p
  have hb (p) (_ : p ∈ s) : c p = (if p = x then u else 1) * b p := by
    by_cases he : p = x <;> simp [b, he, hr]
  refine ⟨x, hx, b, ?_, hb⟩
  rw [prod_congr rfl hb, prod_mul_distrib, prod_ite_eq', if_pos hx] at h
  exact Nat.eq_of_mul_eq_mul_left hu.pos h

-- If the order of 2 is maximal, every nonzero field element occurs.
private lemma powers_cover {l : ℕ} [Fact l.Prime] (h2 : (2 : ZMod l) ≠ 0)
    (hord : orderOf (2 : ZMod l) = l - 1) (x : ZMod l) (hx : x ≠ 0) :
    ∃ i < l - 1, (2 : ZMod l)^i = x := by
  classical
  have h : (range (l-1)).image (fun i => (2 : ZMod l)^i) = univ.erase 0 := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i, _, rfl⟩ := mem_image.mp hz
      exact mem_erase.mpr ⟨pow_ne_zero _ h2, mem_univ _⟩
    · have hi : Set.InjOn (fun i => (2 : ZMod l)^i) (↑(range (l-1)) : Set ℕ) := by
        rw [← hord, coe_range]
        exact pow_injOn_Iio_orderOf
      rw [card_image_of_injOn hi, card_range, card_erase_of_mem (mem_univ _),
        card_univ, ZMod.card]
  have ht : x ∈ (range (l-1)).image (fun i => (2 : ZMod l)^i) :=
    h.symm ▸ (show x ∈ univ.erase 0 from mem_erase.mpr ⟨hx, mem_univ _⟩)
  simpa only [mem_image, mem_range] using ht

-- The ordinary step halves the shifted residue. Unless a zero occurs,
-- each of the two exceptional edges can offset at most l-1 steps.
private lemma must_hit_zero {l x y : ℕ} [Fact l.Prime] {f : ℕ → ℕ} {z : ℕ → ZMod l}
    (h2 : (2 : ZMod l) ≠ 0) (hord : orderOf (2 : ZMod l) = l - 1)
    (hf : Set.BijOn f s s) (hx : x ∈ s) (hy : y ∈ s)
    (hk : 2 * (l - 1) < s.card) (hne : ∀ p ∈ s, z p ≠ 1)
    (hstep : ∀ p ∈ s, p ≠ x → p ≠ y → 2 * z (f p) = z p) :
    ∃ p ∈ s, z p = 0 := by
  by_contra! hzero
  choose! r hr he using fun p (hp : p ∈ s) => powers_cover h2 hord (z p) (hzero p hp)
  have bound (p) (hp : p ∈ s) :
      r (f p) + 1 ≤ r p + (if p = x then l - 1 else 0) +
        (if p = y then l - 1 else 0) := by
    have hfp := hf.mapsTo hp
    have h1 := hr (f p) hfp
    by_cases ex : p = x
    · rw [if_pos ex]
      omega
    rw [if_neg ex]
    by_cases ey : p = y
    · rw [if_pos ey]
      omega
    rw [if_neg ey, add_zero, add_zero]
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show r p ≠ 0 by
      intro h
      exact hne p hp (by rw [← he p hp, h, pow_zero]))
    have h2p := he p hp
    rw [hj, pow_succ'] at h2p
    have hv : (2 : ZMod l) ^ r (f p) = 2 ^ j := by
      rw [he _ hfp]
      exact mul_left_cancel₀ h2 ((hstep p hp ex ey).trans h2p.symm)
    have hp' := hr p hp
    have hj' : r (f p) = j := pow_injOn_Iio_orderOf
      (show r (f p) < orderOf (2 : ZMod l) by omega)
      (show j < orderOf (2 : ZMod l) by omega) hv
    omega
  have hsum := sum_le_sum bound
  have hperm : (∑ p ∈ s, r (f p)) = ∑ p ∈ s, r p :=
    sum_nbij f (fun _ h => hf.mapsTo h) hf.injOn hf.surjOn fun _ _ => rfl
  simp only [sum_add_distrib, hperm, sum_const, smul_eq_mul, mul_one,
    sum_ite_eq', if_pos hx, if_pos hy] at hsum
  omega

/-- Starting with shifted residue zero, a label u gives a power of 2.
    No ordinary steps can then bring the residue to an input where v
    would give zero. The value 1 is forbidden throughout. -/
def BlocksReturn (l u v : ℕ) : Prop :=
  ∃ e : ℕ, 2 * (2 : ZMod l) ^ e = 1 - u ∧
    ∀ i ≤ e, (v : ZMod l) * ((2 : ZMod l)^i - 1) + 1 ≠ 0

private lemma leaves_set {f : ℕ → ℕ}
    (hc : ∀ t : Finset ℕ, t ⊆ s → t.Nonempty → (∀ p ∈ t, f p ∈ t) → t = s)
    (hf : Set.MapsTo f s s) (P : ℕ → Prop) (hin : ∃ p ∈ s, P p)
    (hout : ∃ q ∈ s, ¬ P q) : ∃ p ∈ s, P p ∧ ¬ P (f p) := by
  classical
  by_contra! hh
  obtain ⟨p,hp,hpin⟩ := hin
  obtain ⟨q,hq,hqout⟩ := hout
  have ht : s.filter P = s :=
    hc _ (filter_subset ..) ⟨p,mem_filter.mpr ⟨hp,hpin⟩⟩ (by
      intro r hr
      obtain ⟨hr,hr'⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨hf hr, hh r hr hr'⟩)
  exact hqout (mem_filter.mp (show q ∈ s.filter P by rw [ht]; exact hq)).2

private lemma cannot_return {l x y u v : ℕ} [Fact l.Prime] {f : ℕ → ℕ} {z : ℕ → ZMod l}
    (h2 : (2 : ZMod l) ≠ 0) (hf : Set.MapsTo f s s)
    (hc : ∀ t : Finset ℕ, t ⊆ s → t.Nonempty → (∀ p ∈ t, f p ∈ t) → t = s)
    (hne : ∀ p ∈ s, z p ≠ 1)
    (hstep : ∀ p ∈ s, p ≠ x → p ≠ y → 2 * z (f p) = z p)
    (hx : x ∈ s) (hz : z x = 0) (hstart : 2 * z (f x) = 1 - u)
    (hstop : (v : ZMod l) * (z y - 1) + 1 = 0)
    (hb : BlocksReturn l u v) : False := by
  classical
  obtain ⟨e,he,ha⟩ := hb
  let P (p : ℕ) := ∃ i ≤ e, (2 : ZMod l)^i = z p
  have hnx : ¬ P x := by
    rintro ⟨i,_,hi⟩
    exact pow_ne_zero i h2 (hi.trans hz)
  have hv : P (f x) := ⟨e,le_rfl,mul_left_cancel₀ h2 (he.trans hstart.symm)⟩
  obtain ⟨p,hp,hp',hn⟩ := leaves_set hc hf P ⟨_,hf hx,hv⟩ ⟨_,hx,hnx⟩
  have hx' : p ≠ x := fun h => hnx (h ▸ hp')
  obtain ⟨i,hi,heq⟩ := hp'
  have hy' : p ≠ y := by
    intro h
    apply ha i hi
    rw [heq,h]
    exact hstop
  cases i with
  | zero => exact hne p hp (heq.symm.trans (pow_zero _))
  | succ j =>
    refine hn ⟨j, by omega, mul_left_cancel₀ h2 ?_⟩
    rw [← pow_succ', heq, hstep p hp hx' hy']

private lemma two_changes {l u v M : ℕ} (hl : l.Prime) (hl3 : 3 < l)
    (hord : orderOf (2 : ZMod l) = l - 1)
    (hu : u.Prime) (hv : v.Prime)
    (hb : BlocksReturn l u v) (hb' : BlocksReturn l v u)
    (hp : ∀ p ∈ s, Nat.Prime p)
    (he : (∏ p ∈ s, (2 * p + 1)) = (2 ^ s.card + 1) * ∏ p ∈ s, p)
    (hk : 2 * (l - 1) < s.card)
    (hprod : 2 ^ s.card + 1 = u * (v * M))
    (hrest : ∀ d : ℕ, d ∣ M → (d : ZMod l) = 1) : False := by
  let : Fact l.Prime := ⟨hl⟩
  obtain ⟨f,c,hf,heq,hm,hcl⟩ := single_cycle hp he (card_pos.mp (by omega))
  obtain ⟨x,hx,b,hbprod,hbx⟩ := take_prime hu (hm.trans hprod)
  obtain ⟨y,hy,t,htprod,hty⟩ := take_prime hv hbprod
  have h2 : (2 : ZMod l) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 l).mp h)
    omega
  let z (p : ℕ) := (p : ZMod l) + 1
  have hne (p) (h : p ∈ s) : z p ≠ 1 := by
    have hne' : (p : ZMod l) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hl (hp _ h)]
      have := large hp he (by omega) p h
      omega
    simpa [z] using hne'
  have hrel (p) (h : p ∈ s) : 2 * z (f p) = (c p : ZMod l) * (z p - 1) + 1 := by
    have ht := congrArg (Nat.cast : ℕ → ZMod l) (heq p h)
    push_cast at ht
    unfold z
    linear_combination ht
  have hval (p) (h : p ∈ s) : (c p : ZMod l) =
      (if p = x then (u : ZMod l) else 1) * (if p = y then (v : ZMod l) else 1) := by
    have ht := hrest (t p) (htprod ▸ dvd_prod_of_mem t h)
    rw [hbx p h,hty p h]
    simp [ht, apply_ite Nat.cast]
  have step (p) (h : p ∈ s) (hn : p ≠ x) (hn' : p ≠ y) : 2 * z (f p) = z p := by
    simp [hrel p h, hval p h, hn, hn']
  have hz := must_hit_zero h2 hord hf hx hy hk hne step
  have hw : ∃ p ∈ s, z p ≠ 0 := by
    by_contra! h
    have ht : (∏ p ∈ s, (c p : ZMod l)) = 1 := prod_eq_one (by
      intro p hp'
      have he' := hrel p hp'
      rw [h p hp',h _ (hf.mapsTo hp')] at he'
      linear_combination he')
    rw [← Nat.cast_prod,hm] at ht
    push_cast at ht
    exact pow_ne_zero s.card h2 (by linear_combination ht)
  obtain ⟨a,ha,ha0,hfa⟩ := leaves_set hcl hf.mapsTo (fun p => z p = 0) hz hw
  obtain ⟨d,hd,hd0,hfd⟩ := leaves_set hcl hf.mapsTo (fun p => z p ≠ 0)
    hw (by simpa only [not_not] using hz)
  replace hfd : z (f d) = 0 := not_not.mp hfd
  have had : a ≠ d := fun h => hd0 (h ▸ ha0)
  have ha' : a = x ∨ a = y := by
    by_contra! hh
    exact hfa (mul_eq_zero.mp ((step a ha hh.1 hh.2).trans ha0) |>.resolve_left h2)
  have hd' : d = x ∨ d = y := by
    by_contra! hh
    exact hd0 (by rw [← step d hd hh.1 hh.2,hfd,mul_zero])
  have aa := hrel a ha
  have dd := hrel d hd
  rw [hval a ha,ha0] at aa
  rw [hval d hd,hfd] at dd
  rcases ha' with rfl | rfl <;> rcases hd' with rfl | rfl
  · exact had rfl
  · simp [had,Ne.symm had] at aa dd
    exact cannot_return h2 hf.mapsTo hcl hne step ha ha0 (by linear_combination aa)
      dd.symm hb
  · simp [had,Ne.symm had] at aa dd
    exact cannot_return h2 hf.mapsTo hcl hne (fun p h i j => step p h j i)
      ha ha0 (by linear_combination aa) dd.symm hb'
  · exact had rfl

-- The quotient is an alternating geometric sum. At any old prime r it
-- reduces to l^j, so it has no old prime factors when l does not divide
-- the original number.
private lemma new_factors {m l j : ℕ} (hl : l.Prime) (ho : Odd l)
    (hn : ¬ l ∣ 2^m + 1) :
    ∃ w : ℕ, 2^(m*l^j) + 1 = (2^m+1)*w ∧
      ∀ r : ℕ, r.Prime → r ∣ w → (r : ZMod l) = 1 := by
  let t : ℤ := ∑ i ∈ range (l^j), (-(2 : ℤ)^m)^i
  have ht : ((2^m+1 : ℕ) : ℤ) * t = ((2^(m*l^j)+1 : ℕ) : ℤ) := by
    have he := mul_geom_sum (-(2 : ℤ)^m) (l^j)
    rw [ho.pow.neg_pow] at he
    unfold t
    push_cast
    rw [pow_mul]
    linear_combination -he
  obtain ⟨w,hw⟩ : 2^m+1 ∣ 2^(m*l^j)+1 := by
    have hd : ((2^m+1 : ℕ) : ℤ) ∣ ((2^(m*l^j)+1 : ℕ) : ℤ) := ⟨t,ht.symm⟩
    exact_mod_cast hd
  have htw : t = (w : ℤ) := by
    rw [hw, Nat.cast_mul] at ht
    exact mul_left_cancel₀ (by positivity) ht
  refine ⟨w, hw, fun r hr hrw => ?_⟩
  apply prime_residue hl hr ho (hw.symm ▸ dvd_mul_of_dvd_right hrw (2^m+1))
  intro hrm
  have hc : -(2 : ZMod r)^m = 1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hrm
    push_cast at h
    linear_combination -h
  have he := congrArg (Int.cast : ℤ → ZMod r) htw
  unfold t at he
  push_cast at he
  rw [(ZMod.natCast_eq_zero_iff w r).mpr hrw] at he
  have hr0 : r ∣ l^j := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    simpa [hc] using he
  have hrl := (Nat.prime_dvd_prime_iff_eq hr hl).mp (hr.dvd_of_dvd_pow hr0)
  exact (hn (hrl ▸ hrm)).elim

/-- Two prime factors of 2^m+1 may be nontrivial modulo l, even if
    they are equal. The obstruction persists for all counts m*l^j
    above the threshold in hk'. -/
theorem squarefree_two_lift {n m l j u v w : ℕ} (hs : Squarefree n) (hl : l.Prime)
    (hl3 : 3 < l) (hord : orderOf (2 : ZMod l) = l - 1)
    (hu : u.Prime) (hv : v.Prime) (hn : ¬ l ∣ 2^m+1)
    (hfac : 2^m+1 = u*(v*w))
    (hw : ∀ r : ℕ, r.Prime → r ∣ w → (r : ZMod l) = 1)
    (hb : BlocksReturn l u v) (hb' : BlocksReturn l v u)
    (hk : n.primeFactors.card = m*l^j) (hk' : 2 * (l - 1) < n.primeFactors.card) :
    a n ≠ n := by
  intro ha
  obtain ⟨t, ht, hrt⟩ := new_factors (j := j) hl (hl.odd_of_ne_two (by omega)) hn
  have hp : 2^n.primeFactors.card+1 = u*(v*(w*t)) := by
    rw [hk, ht, hfac, mul_assoc, mul_assoc]
  apply two_changes hl hl3 hord hu hv hb hb' (fun _ => Nat.prime_of_mem_primeFactors)
    (squarefree_product hs ha) hk' hp
  intro d
  induction d using Nat.recOnMul with
  | zero =>
    intro hd
    have h := zero_dvd_iff.mp hd
    rw [h,mul_zero,mul_zero] at hp
    exact (Nat.succ_ne_zero _ hp).elim
  | one => simp
  | prime p h =>
    intro hd
    exact (h.dvd_mul.mp hd).elim (hw p h) (hrt p h)
  | mul x y hx hy =>
    intro hd
    rw [Nat.cast_mul,hx ((dvd_mul_right ..).trans hd),hy ((dvd_mul_left ..).trans hd),mul_one]

/-- Two occurrences of 3 in 2^3+1, with 13 as the modulus. -/
theorem squarefree_three_thirteen {n j : ℕ} (hs : Squarefree n) (hj : 0 < j)
    (hk : n.primeFactors.card = 3 * 13 ^ j) : a n ≠ n := by
  have h13 : Nat.Prime 13 := by decide
  have ho : orderOf (2 : ZMod 13) = 13 - 1 :=
    (orderOf_eq_iff (by decide : 0 < 13 - 1)).mpr (by decide)
  have hb : BlocksReturn 13 3 3 := ⟨6, by decide, by decide⟩
  have he : 2 * (13 - 1) < n.primeFactors.card := by
    have hg : 13^1 ≤ 13^j := Nat.pow_le_pow_right (by decide) hj
    rw [pow_one] at hg
    omega
  exact squarefree_two_lift (w := 1) hs h13 (by decide) ho (by decide : Nat.Prime 3)
    (by decide : Nat.Prime 3) (by decide) (by decide)
    (fun _ h hd => (h.not_dvd_one hd).elim) hb hb hk he

/-- Distinct exceptional primes 3 and 11, with 29 as the modulus. -/
theorem squarefree_five_twentynine {n j : ℕ} (hs : Squarefree n) (hj : 0 < j)
    (hk : n.primeFactors.card = 5 * 29 ^ j) : a n ≠ n := by
  have h29 : Nat.Prime 29 := by decide
  have ho : orderOf (2 : ZMod 29) = 29 - 1 :=
    (orderOf_eq_iff (by decide : 0 < 29 - 1)).mpr (by decide)
  have hb : BlocksReturn 29 3 11 := ⟨14, by decide, by decide⟩
  have hb' : BlocksReturn 29 11 3 := ⟨8, by decide, by decide⟩
  have he : 2 * (29 - 1) < n.primeFactors.card := by
    have hg : 29^1 ≤ 29^j := Nat.pow_le_pow_right (by decide) hj
    rw [pow_one] at hg
    omega
  exact squarefree_two_lift (w := 1) hs h29 (by decide) ho (by decide : Nat.Prime 3)
    (by decide : Nat.Prime 11) (by decide) (by decide)
    (fun _ h hd => (h.not_dvd_one hd).elim) hb hb' hk he

private lemma cube_comparison (k : ℕ) (h : 3 ≤ k) : 2^k+1 < 3^k := by
  induction k, h using Nat.le_induction with
  | base => decide
  | succ k _ ih => rw [pow_succ, pow_succ]; omega

/-- For k at least three a squarefree fixed point needs both a factor 3
    and a prime factor congruent to 2 modulo 3 in 2^k+1. -/
theorem squarefree_required_factors {n : ℕ} (hs : Squarefree n) (ha : a n = n)
    (hk : 3 ≤ n.primeFactors.card) :
    3 ∣ 2^n.primeFactors.card + 1 ∧
      ∃ r : ℕ, r.Prime ∧ r ∣ 2^n.primeFactors.card + 1 ∧ (r : ZMod 3) = 2 := by
  let S := n.primeFactors
  have hp (p) (h : p ∈ S) := Nat.prime_of_mem_primeFactors h
  have he := squarefree_product hs ha
  obtain ⟨f,c,hf,heq,hm,hcl⟩ := single_cycle hp he (card_pos.mp (show 0 < n.primeFactors.card by omega))
  have hz (p : ℕ) (h : p ∈ S) : (p : ZMod 3) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq (by decide) (hp p h)]
    exact (hk.trans_lt (large hp he hk p h)).ne
  have hrel (p) (h : p ∈ S) : 2 * (f p : ZMod 3) + 1 = (p : ZMod 3) * c p := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 3) (heq p h)
  have hon : ∃ p ∈ S, (p : ZMod 3) = 1 := by
    by_contra! h
    have hall (p) (hp' : p ∈ S) : (c p : ZMod 3) = 1 := by
      have test : ∀ x y z : ZMod 3, x ≠ 0 → y ≠ 0 → x ≠ 1 → y ≠ 1 →
          2 * y + 1 = x * z → z = 1 := by decide
      exact test _ _ _ (hz p hp') (hz _ (hf.mapsTo hp')) (h p hp')
        (h _ (hf.mapsTo hp')) (hrel p hp')
    have ht : (∏ p ∈ S, (c p : ZMod 3)) = 1 := prod_eq_one hall
    rw [← Nat.cast_prod,hm] at ht
    push_cast at ht
    exact pow_ne_zero S.card (by decide : (2 : ZMod 3) ≠ 0) (by linear_combination ht)
  obtain ⟨x,hx,hx1⟩ := hon
  have hoff : ∃ p ∈ S, (p : ZMod 3) ≠ 1 := by
    by_contra! h
    have hd : 3^S.card ∣ ∏ p ∈ S, c p := by
      rw [← prod_const]
      refine prod_dvd_prod_of_dvd _ _ (fun p h' => ?_)
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      have ht := hrel p h'
      rw [h p h', h _ (hf.mapsTo h'), one_mul] at ht
      exact ht.symm.trans (by decide)
    rw [hm] at hd
    exact (cube_comparison _ hk).not_ge (Nat.le_of_dvd (Nat.succ_pos _) hd)
  constructor
  · obtain ⟨p,hp',he'⟩ := hf.surjOn hx
    have ht := hrel p hp'
    rw [he', hx1, show (2 : ZMod 3) * 1 + 1 = 0 by decide] at ht
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp
      ((mul_eq_zero.mp ht.symm).resolve_left (hz p hp'))
    rw [← hm]
    exact hd.trans (dvd_prod_of_mem c hp')
  · obtain ⟨p,hp',h1,h2⟩ := leaves_set hcl hf.mapsTo
      (fun p => (p : ZMod 3) = 1) ⟨x,hx,hx1⟩ hoff
    have ht := hrel p hp'
    rw [h1,one_mul] at ht
    have test : ∀ x : ZMod 3, x ≠ 0 → x ≠ 1 → 2 * x + 1 = 2 := by decide
    have h2c := ht.symm.trans (test _ (hz _ (hf.mapsTo hp')) h2)
    by_contra! h
    have no (d : ℕ) (hd : d ∣ 2^S.card + 1) : (d : ZMod 3) ≠ 2 := by
      induction d using Nat.recOnMul with
      | zero => decide
      | one => decide
      | prime q hq => exact h q hq hd
      | mul u v hu hv =>
        have test' : ∀ x y : ZMod 3, x ≠ 2 → y ≠ 2 → x * y ≠ 2 := by decide
        rw [Nat.cast_mul]
        exact test' _ _ (hu ((dvd_mul_right ..).trans hd)) (hv ((dvd_mul_left ..).trans hd))
    exact no (c p) (hm ▸ dvd_prod_of_mem c hp') h2c

/-- A 3-power lift determined solely by the prime factors of 2^m+1. -/
theorem squarefree_mod_three {n m j : ℕ} (hs : Squarefree n)
    (hbase : ∀ r : ℕ, r.Prime → r ∣ 2^m+1 → (r : ZMod 3) ≠ 2)
    (hk : n.primeFactors.card = m*3^j) (hk' : 3 ≤ n.primeFactors.card) :
    a n ≠ n := by
  intro ha
  obtain ⟨r,hr,hd,he⟩ := (squarefree_required_factors hs ha hk').2
  rw [hk] at hd
  have ht := prime_residue (by decide : Nat.Prime 3) hr (by decide) hd
    (fun h => (hbase r hr h he).elim)
  exact (by decide : (2 : ZMod 3) ≠ 1) (he.symm.trans ht)

-- Each label which is nontrivial modulo l is divisible by an old prime r.
-- Modulo r the next 2m-1 labels cannot all be 1.
private lemma short_gap {l m j : ℕ} (hl : l.Prime) (hl2 : 2 < l)
    (hk : s.card = m * l^j) (hsmall : 2*m < s.card)
    (hp : ∀ p ∈ s, Nat.Prime p) (hb : ∀ p ∈ s, 2^(s.card-1) < p)
    {f c : ℕ → ℕ} (hf : Set.MapsTo f s s) (he : ∀ p ∈ s, 2 * f p + 1 = p * c p)
    (hm : (∏ p ∈ s, c p) = 2 ^ s.card + 1)
    {x : ℕ} (hx : x ∈ s) (hex : (c x : ZMod l) ≠ 1) :
    ∃ r : ℕ, r.Prime ∧ r ∣ 2^m+1 ∧ r ∣ c x ∧
      ∃ i : ℕ, 0 < i ∧ i < 2*m ∧ (c (f^[i] x) : ZMod r) ≠ 1 := by
  have ho : Odd l := hl.odd_of_ne_two (by omega)
  have find (d : ℕ) (hd : d ∣ 2^(m*l^j)+1) (h : (d : ZMod l) ≠ 1) :
      ∃ r : ℕ, r.Prime ∧ r ∣ 2^m+1 ∧ r ∣ d := by
    induction d using Nat.recOnMul with
    | zero => simp at hd
    | one => simp at h
    | prime p h' =>
      refine ⟨p,h',?_,dvd_refl _⟩
      by_contra hno
      exact h (prime_residue hl h' ho hd (fun h => (hno h).elim))
    | mul u v hu hv =>
      by_cases he' : (u : ZMod l) = 1
      · rw [Nat.cast_mul,he',one_mul] at h
        obtain ⟨r,hr,hr',hrv⟩ := hv ((dvd_mul_left ..).trans hd) h
        exact ⟨r,hr,hr',dvd_mul_of_dvd_right hrv _⟩
      obtain ⟨r,hr,hr',hru⟩ := hu ((dvd_mul_right ..).trans hd) he'
      exact ⟨r,hr,hr',dvd_mul_of_dvd_left hru _⟩
  have hdx : c x ∣ 2^(m*l^j)+1 := by rw [← hk,← hm]; exact dvd_prod_of_mem c hx
  obtain ⟨r,hr,hrm,hrx⟩ := find (c x) hdx hex
  refine ⟨r,hr,hrm,hrx,?_⟩
  have hm0 : 0 < m := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,zero_mul] at hk
    omega
  by_contra! hn
  have hpow : (2 : ZMod r)^(2*m) = 1 := by
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hrm
    push_cast at hh
    rw [two_mul,pow_add,eq_neg_of_add_eq_zero_left hh]
    ring
  have he' := advance hf he hx (by omega : 0 < 2*m) hn
  rw [hpow,one_mul,(ZMod.natCast_eq_zero_iff _ _).mpr hrx,mul_zero] at he'
  have hy : f^[2*m] x ∈ s := hf.iterate _ hx
  have heq := (Nat.prime_dvd_prime_iff_eq hr (hp _ hy)).mp
    ((ZMod.natCast_eq_zero_iff _ _).mp (add_right_cancel he'))
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : m+1 ≤ s.card-1)
  rw [pow_succ] at pow
  have := Nat.le_of_dvd (Nat.succ_pos _) hrm
  have := hb _ hy
  have : 0 < 2^m := by positivity
  omega

/-- In a squarefree fixed point, each prime power divisor l^j > 1 of the
number k of prime factors forces two distinct short gaps in the label cycle.
Each starts at an old factor r of 2^(k/l^j)+1, and another label nontrivial
modulo r must follow within the next 2(k/l^j)-1 steps. -/
theorem squarefree_gaps {n : ℕ} (hs : Squarefree n) (ha : a n = n)
    (hk : 3 ≤ n.primeFactors.card) :
    ∃ f c : ℕ → ℕ, Set.BijOn f n.primeFactors n.primeFactors ∧
      (∀ p ∈ n.primeFactors, 2 * f p + 1 = p * c p) ∧
      (∏ p ∈ n.primeFactors, c p) = 2 ^ n.primeFactors.card + 1 ∧
      (∀ t : Finset ℕ, t ⊆ n.primeFactors → t.Nonempty →
        (∀ p ∈ t, f p ∈ t) → t = n.primeFactors) ∧
      ∀ l m j : ℕ, l.Prime → 2 < l → 0 < j → n.primeFactors.card = m * l^j →
        (∃ x ∈ n.primeFactors, ∃ y ∈ n.primeFactors, x ≠ y ∧
          (c x : ZMod l) ≠ 1 ∧ (c y : ZMod l) ≠ 1) ∧
        ∀ z ∈ n.primeFactors, (c z : ZMod l) ≠ 1 →
          ∃ r : ℕ, r.Prime ∧ r ∣ 2^m+1 ∧ r ∣ c z ∧
            ∃ i : ℕ, 0 < i ∧ i < 2*m ∧ (c (f^[i] z) : ZMod r) ≠ 1 := by
  have hp (p : ℕ) (h : p ∈ n.primeFactors) := Nat.prime_of_mem_primeFactors h
  have he := squarefree_product hs ha
  obtain ⟨f,c,hf,heq,hm,hcl⟩ := single_cycle hp he (card_pos.mp (by omega))
  refine ⟨f,c,hf,heq,hm,hcl,?_⟩
  intro l m j hl hl2 hj h
  have hlk : l ≤ n.primeFactors.card := Nat.le_of_dvd (by omega)
    (by rw [h]; exact dvd_mul_of_dvd_right (dvd_pow_self l hj.ne') _)
  have hsmall : 2*m < n.primeFactors.card := by
    have hm0 : 0 < m := by
      by_contra! h'
      rw [Nat.eq_zero_of_le_zero h',zero_mul] at h
      omega
    have hl' : l ≤ l^j := Nat.le_of_dvd (pow_pos hl.pos _) (dvd_pow_self l hj.ne')
    rw [h,mul_comm m]
    exact Nat.mul_lt_mul_of_pos_right (hl2.trans_le hl') hm0
  refine ⟨two_labels hl hl2 (by omega) hf heq hm hcl ?_,
    fun _ => short_gap hl hl2 h hsmall hp (prime_bound hp he hk) hf.mapsTo heq hm⟩
  intro p h'
  rw [Ne,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq hl (hp p h')]
  exact (hlk.trans_lt (large hp he hk p h')).ne

/-- A squarefree fixed point with at least three prime factors has at least
three distinct prime divisors p for which 2p+1 is composite. -/
theorem squarefree_three_composites {n : ℕ} (hs : Squarefree n) (ha : a n = n)
    (hk : 3 ≤ n.primeFactors.card) :
    3 ≤ (n.primeFactors.filter fun p => ¬ Nat.Prime (2*p+1)).card := by
  let S := n.primeFactors
  have hp (p) (h : p ∈ S) := Nat.prime_of_mem_primeFactors h
  have hb := large hp (squarefree_product hs ha) hk
  obtain ⟨f,c,hf,heq,hm,hcl,hgaps⟩ := squarefree_gaps hs ha hk
  have h3 := (squarefree_required_factors hs ha hk).1
  have ho : ¬ 2 ∣ S.card := by
    rintro ⟨u,hu⟩
    have ht := (ZMod.natCast_eq_zero_iff _ _).mpr h3
    push_cast at ht
    change (2 : ZMod 3)^S.card + 1 = 0 at ht
    rw [hu,pow_mul,show (2 : ZMod 3)^2 = 1 by decide,one_pow] at ht
    exact (by decide : (1 : ZMod 3)+1 ≠ 0) ht
  have hkS : 3 ≤ S.card := hk
  obtain ⟨l,hl,hd⟩ := Nat.exists_prime_and_dvd (show S.card ≠ 1 by omega)
  have hl2 : 2 < l := lt_of_le_of_ne hl.two_le (fun h => ho (h.symm ▸ hd))
  obtain ⟨m,hk'⟩ := hd
  have hsmall : 2*m < S.card := by
    have hm0 : 0 < m := by
      have : 3 ≤ S.card := hk
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,mul_zero] at hk'
      omega
    exact (Nat.mul_lt_mul_of_pos_right hl2 hm0).trans_eq hk'.symm
  obtain ⟨⟨x,hx,y,hy,hxy,hcx,hcy⟩,gap⟩ := hgaps l m 1 hl hl2 (by decide)
    (by rw [pow_one,mul_comm]; exact hk')
  rw [← hm] at h3
  obtain ⟨b,hb',hcb⟩ := ((by decide : Nat.Prime 3).prime.dvd_finsetProd_iff c).mp h3
  have hfb : f b ∈ S := hf.mapsTo hb'
  have hfb' : f b ≠ b := (return_time hf hcl hb').2 1 (by decide) (by omega)
  have hcb' : c b ≠ 1 := fun h => (by decide : ¬ 3 ∣ 1) (h ▸ hcb)
  have hcf : c (f b) ≠ 1 := by
    intro h
    have h1 := congrArg (Nat.cast : ℕ → ZMod 3) (heq b hb')
    have h2 := congrArg (Nat.cast : ℕ → ZMod 3) (heq _ hfb)
    push_cast at h1 h2
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hcb,mul_zero] at h1
    rw [h,Nat.cast_one,mul_one] at h2
    have test : ∀ u v : ZMod 3, 2*u+1 = 0 → 2*v+1 = u → v = 0 := by decide
    have hd' := (ZMod.natCast_eq_zero_iff _ _).mp (test _ _ h1 h2)
    have hff : f (f b) ∈ S := hf.mapsTo hfb
    exact (hk.trans_lt (hb _ hff)).ne
      ((Nat.prime_dvd_prime_iff_eq (by decide) (hp _ hff)).mp hd')
  obtain ⟨z,hz,hcz,hzb,hzf⟩ : ∃ z ∈ S, c z ≠ 1 ∧ z ≠ b ∧ z ≠ f b := by
    by_contra! h
    have only (p) (h' : p ∈ S) (he' : (c p : ZMod l) ≠ 1) (hne : p ≠ b) : p = f b :=
      h p h' (fun h'' => he' (by rw [h'',Nat.cast_one])) hne
    have hex : (c (f b) : ZMod l) ≠ 1 := by
      by_cases hxb : x = b
      · rwa [← only y hy hcy (fun h' => hxy (hxb.trans h'.symm))]
      rwa [← only x hx hcx hxb]
    obtain ⟨r,_,_,_,i,hi,hi',hi''⟩ := gap _ hfb hex
    have ht := return_time hf hcl hb'
    have hne : f^[i] (f b) ≠ b := by
      rw [← Function.iterate_succ_apply]
      exact ht.2 _ (by omega) ((Nat.succ_le_of_lt hi').trans_lt hsmall)
    have hne' := (return_time hf hcl hfb).2 i hi (hi'.trans hsmall)
    exact hne' (h _ (hf.mapsTo.iterate i hfb)
      (fun h' => hi'' (by rw [h',Nat.cast_one])) hne)
  let U := n.primeFactors.filter fun p => ¬ Nat.Prime (2*p+1)
  have composite (p) (hp' : p ∈ S) (hne : c p ≠ 1) : f p ∈ U := by
    refine mem_filter.mpr ⟨hf.mapsTo hp',fun h => ?_⟩
    have hd' : p ∣ 2 * f p + 1 := ⟨_,heq p hp'⟩
    have ht := ((Nat.dvd_prime h).mp hd').resolve_left (hp p hp').ne_one
    exact hne (Nat.eq_of_mul_eq_mul_left (hp p hp').pos
      (by rw [← heq p hp',mul_one,← ht]))
  have hsub : {f z, f (f b), f b} ⊆ U := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨composite z hz hcz,composite _ hfb hcf,composite _ hb' hcb'⟩
  have h₁ : f z ≠ f (f b) := fun h => hzf (hf.injOn hz hfb h)
  have h₂ : f z ≠ f b := fun h => hzb (hf.injOn hz hb' h)
  have h₃ : f (f b) ≠ f b := fun h => hfb' (hf.injOn hfb hb' h)
  exact le_trans (by simp [h₁,h₂,h₃]) (card_le_card hsub)

end OeisA245211
