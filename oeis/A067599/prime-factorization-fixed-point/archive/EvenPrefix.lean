import EvenSuffix

/-!
# From a powerful fixed point ending in 2 to the finite check

The small-prime recursion uses the same prefix inequality as the
odd case, now allowing 2 and excluding 5. The two ranges of exponents
are split where the exponent itself gains a decimal place.
-/

namespace DecimalFixedPoint.Even

open OeisA67599
open DecimalFixedPoint.Odd
open Tail

def Correct : List Small → Prop
  | [] => True
  | x::xs => x.place = shift x.p ∧
    x.num = units ((x::xs).map Small.p) ∧ x.den = Tail.cost ((x::xs).map Small.p) ∧
    Correct xs

theorem correct : Correct little := by
  unfold little
  simp only [Correct]
  decide +kernel

variable {n a m p : ℕ} {xs : List Small} {s l : List ℕ}

theorem spaceFor_iff (x : Small) (a m : ℕ) :
    spaceFor x a m = true ↔ m*x.den < (a+1)*x.num := by
  change (!Nat.ble ((a+1)*x.num) (m*x.den)) = true ↔ _
  simp [← Bool.not_eq_true, Nat.ble_eq, not_le]

theorem needed (hc : Correct xs) (hs : s.Sublist (xs.map Small.p))
    (hg : ∀ p ∈ s, good n p) (h : Fits n l (fill n s a) (m*value n s)) :
    spaceFor (xs.headD bottom) a m = true := by
  have hw : window n s l 1 a m := by simpa only [window, mul_one] using h.band
  have hv := prefix_limit hs hg (fun p hp => (h.reg p hp).1)
    (fun p hp => (h.reg p hp).2.1) hw
  rw [mul_one] at hv
  rw [spaceFor_iff]
  cases xs with
  | nil => exact hv
  | cons x xs =>
    rw [Correct] at hc
    rw [List.headD_cons, hc.2.1, hc.2.2.1]
    exact hv

theorem small_active {next : ℕ → ℕ → Test} {x : Small} {e i count : ℕ} (hp : 0 < p)
    (hv : spaceFor x (a+e) (m*p^e) = true) (hi : i ≤ e) (hj : e < i+count)
    (ht : (smallPowers next p a x count i (m*p^i)).valid = true) :
    (next (a+e) (m*p^e)).valid = true := by
  induction count generalizing i with
  | zero => omega
  | succ c ih =>
    change (bif spaceFor x (a+i+c) (m*p^i) then Test.both (next (a+i) (m*p^i))
      (smallPowers next p a x c (i+1) (m*p^i*p)) else Test.ok).valid = true at ht
    have hf : spaceFor x (a+i+c) (m*p^i) = true := by
      rw [spaceFor_iff] at hv ⊢
      have h₁ := Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp hi)
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h₁) (hv.trans_le
        (Nat.mul_le_mul_right _ (by omega)))
    rw [hf, Bool.cond_true, Test.valid, Bool.and_eq_true, mul_assoc, ← pow_succ] at ht
    by_cases h : i = e
    · subst i
      exact ht.1
    · exact ih (by omega) (by omega) ht.2

theorem prefixes_sound (hc : Correct xs) (hs : s.Sublist (xs.map Small.p))
    (hg : ∀ p ∈ s, good n p) (hl : Select medium l)
    (h : Fits n l (fill n s a) (m*value n s))
    (ht : (prefixes (branch wall medium) xs a m).valid = true) : False := by
  induction xs generalizing s a m with
  | nil =>
    have : s = [] := by simpa using hs
    subst s
    have hh : Fits n l a m := by simpa [fill, value] using h
    have he : m%2 = 0 := by
      have hd : m*value n l % 2 = 0 := by have := hh.digit; omega
      rw [Nat.mul_mod, odd_value hh.reg, mul_one, Nat.mod_mod] at hd
      exact hd
    simp only [prefixes, Bool.cond_eq_ite, Nat.beq_eq, if_pos (show Nat.mod m 2 = 0 from he)] at ht
    exact branch_sound hl hh ht
  | cons x xs ih =>
    have hp := needed hc hs hg h
    rw [List.headD_cons] at hp
    rw [prefixes, hp, Bool.cond_true, Test.valid, Test.valid, Bool.and_eq_true,
      Bool.and_eq_true] at ht
    rw [Correct] at hc
    rw [List.map_cons] at hs
    cases hs with
    | cons =>
      exact ih hc.2.2.2 (by assumption) hg h ht.1
    | @cons_cons s _ _ hs =>
      have hr := hg x.p (by simp)
      have hg' (p : ℕ) (hm : p ∈ s) := hg p (List.mem_cons_of_mem x.p hm)
      let e := n.factorization x.p
      let b := a*x.place + x.p
      have hn : Fits n l (fill n s (b*shift e + e)) (m*x.p^e*value n s) := by
        unfold b e
        rw [hc.1, mul_assoc]
        simpa only [fill, List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
          value, List.map_cons, List.prod_cons, concatenateNats, shift] using h
      have hv := needed hc.2.2.2 hs hg' hn
      apply ih hc.2.2.2 hs hg' hn
      have h₂ : 2 ≤ e := hr.2.1
      have h₃ : e ≤ 26 := hr.2.2
      by_cases he : e < 10
      · rw [shift_digit (by omega) he] at hv ⊢
        apply small_active hr.1.pos hv h₂ (by omega : e < 2+8)
        rw [pow_two, ← mul_assoc]
        exact ht.2.1
      · have hw : shift e = 100 := by
          have hl := (Nat.lt_digits_length_iff (b := 10) (k := 1) (by decide) e).mpr
            (by norm_num; omega)
          have hu := (Nat.digits_length_le_iff (b := 10) (k := 2) (by decide) e).mpr
            (by norm_num; omega)
          unfold shift
          rw [show (Nat.digits 10 e).length = 2 by omega]
          rfl
        rw [hw] at hv ⊢
        exact small_active hr.1.pos hv (by omega : 10 ≤ e) (by omega : e < 10+17) ht.2.2

theorem select_medium (ho : l.Pairwise (· < ·)) (hr : ∀ p ∈ l, regular n p) :
    Select medium l := by
  have split {u : List ℕ} (hh : u.Pairwise (· < ·)) :
      ∃ v r, u = v ++ r ∧ (∀ p ∈ v, p < 317) ∧ (∀ p ∈ r, 317 ≤ p) := by
    induction u with
    | nil => exact ⟨[],[],rfl,by simp⟩
    | cons p u ih =>
      rw [List.pairwise_cons] at hh
      by_cases hp : p < 317
      · obtain ⟨v,r,h,hv,hr⟩ := ih hh.2
        exact ⟨p::v,r,by simp [h],by simpa using And.intro hp hv,hr⟩
      · refine ⟨[],p::u,rfl,by simp,?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl|h
        · omega
        · have := hh.1 q h
          omega
  obtain ⟨v,r,h,hv,hr'⟩ := split ho
  subst l
  apply Select.start _ hr'
  apply Cube.ordered_sublist (List.pairwise_append.mp ho).1 (by decide +kernel)
  intro p hp
  obtain ⟨hg,hp',_⟩ := hr p (List.mem_append_left _ hp)
  have chk : ∀ i : Fin 317, 37 ≤ i.val → i.val.Prime → i.val ∈ medium.map Gate.p := by
    decide +kernel
  exact chk ⟨p,hv p hp⟩ hp' hg.1

theorem large_regular (hn : 2 ≤ n) (ha : OeisA67599.a n = n) (hf : few n 2 = 0)
    (hp : p ∈ n.primeFactors) (hr : 2 ≤ n.factorization p) (hb : 37 ≤ p) : regular n p := by
  have ht := repeated_bound hn ha hp hr
  rw [hf, pow_zero, mul_one, mul_zero, add_zero] at ht
  refine ⟨⟨Nat.prime_of_mem_primeFactors hp,hr,ht.2⟩,hb,ht.1,?_⟩
  have he := Weight.exponent_bound (.inl rfl) hn ha hp hr
  rw [hf, pow_zero,mul_one,show Weight.budget 2 = 2500000 from rfl] at he
  by_contra! h
  have h₁ := shift_le_hundred (show n.factorization p < 100 by omega)
  have h₂ : 37^8 ≤ p^(n.factorization p-2) :=
    (Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  omega

theorem even_impossible (hn : 2 ≤ n) (ha : OeisA67599.a n = n)
    (hr : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p) (hd : n%10 = 2)
    (ht : allCases.valid = true) : False := by
  have hf : few n 2 = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
    fun p hp => not_lt.mpr (hr p hp))
  have hsort : n.primeFactorsList.dedup.SortedLE := List.sortedLE_iff_pairwise.mpr
    ((Nat.primeFactorsList_sorted n).pairwise.sublist (List.dedup_sublist _))
  have ho := (hsort.sortedLT_of_nodup (List.nodup_dedup _)).pairwise
  obtain ⟨u,l,he,hu,hl⟩ := split_list ho
  rw [he,List.pairwise_append] at ho
  have hm (p : ℕ) : p ∈ n.primeFactors ↔ p ∈ u ++ l := by
    rw [Nat.primeFactors,List.mem_toFinset,← List.mem_dedup,he]
  have hg (p : ℕ) (hp : p ∈ u) : good n p := by
    have h := (hm p).mpr (List.mem_append_left _ hp)
    have hb := (repeated_bound hn ha h (hr p h)).2
    rw [hf,mul_zero,add_zero] at hb
    exact ⟨Nat.prime_of_mem_primeFactors h,hr p h,hb⟩
  have hsub : u.Sublist (little.map Small.p) := by
    apply Cube.ordered_sublist ho.1 (by decide +kernel)
    intro p hp
    have ch : ∀ i : Fin 37, i.val.Prime → i.val ≠ 5 → i.val ∈ little.map Small.p := by
      decide +kernel
    apply ch ⟨p,hu p hp⟩ (hg p hp).1
    change p ≠ 5
    have h := Nat.dvd_of_mem_primeFactors ((hm p).mpr (List.mem_append_left _ hp))
    rintro rfl
    omega
  have hreg (p : ℕ) (hp : p ∈ l) : regular n p := by
    have h := (hm p).mpr (List.mem_append_right _ hp)
    exact large_regular hn ha hf h (hr p h) (hl p hp)
  have hn' : (u ++ l).toFinset = n.primeFactors := by
    ext p
    rw [List.mem_toFinset,hm]
  have hnod : (u++l).Nodup := he ▸ List.nodup_dedup _
  have hv := Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)
  rw [← hn',List.prod_toFinset _ hnod,List.map_append,List.prod_append] at hv
  have hm' : n = 1*value n u*value n l := by rw [one_mul]; exact hv
  have hfa : n = fill n l (fill n u 0) := by
    simp only [OeisA67599.a,if_neg (not_lt.mpr hn),Nat.primeFactorsList_count_eq,he,List.flatMap_append,
      List.foldl_append] at ha
    exact ha.symm
  apply prefixes_sound correct hsub hg (select_medium ho.2.1 hreg) _ ht
  exact ⟨hm'.symm.trans hfa,hm' ▸ hd,hreg⟩

end DecimalFixedPoint.Even
