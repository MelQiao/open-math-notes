import Tail
/-!
# Odd powerful numbers cannot be decimal fixed points

When the final exponent is three, neither two nor five can occur.
After the primes at most 31, a large-prime search needs only the
interval for the product of the remaining decimal weights.
-/

namespace DecimalFixedPoint.Odd
open OeisA67599
open Tail

def sq (l : List ℕ) := (l.map (fun p => p^2)).prod
def sw (l : List ℕ) := (l.map (fun p => shift p * 10)).prod

def above : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], a,b,m => decide (m < a ∨ b ≤ m)
  | p :: ps, a,b,m =>
    if b ≤ m then true
    else if a ≤ m then false
    else if b ≤ 50*m ∧ m * sq (p::ps) < a * sw (p::ps) then true
    else
      let t := shift p * 10
      above ps a b m &&
        (if b*t ≤ m*p^2 then true
         else if b ≤ 50*m then above ps (a*t) (b*t) (m*p^2)
         else (List.range 25).all fun i =>
           let w := shift p * shift (i+2)
           above ps (a*w) (b*w) (m*p^(i+2)))

-- When all unused large primes are squares, their product is either
-- 1 or 9 modulo 40, because the last digit rules out 2 and 5.
def below (ls : List ℕ) (d q : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], a,m =>
      if (a+1)*d ≤ m then true
      else if (a+1)*d ≤ 50*m ∧ (10*q+3)%40 ≠ m%40 ∧ (10*q+3)%40 ≠ 9*m%40 then true
      else above ls (a*d) ((a+1)*d) m
  | p :: ps, a,m =>
    if (a+1)*d*units (p :: ps) ≤ m*cost (p :: ps) then true
    else below ls d q ps a m && (List.range 6).all (fun i =>
      below ls d q ps ((a*shift p+p)*10+(i+2)) (m*p^(i+2)))

def base : List ℕ := [3,7,11,13,17,19,23,29,31]
def large (q : ℕ) :=
  ((List.range q).filter (fun p => decide (37 ≤ p ∧ p.Prime))).insertionSort
    (fun p r => r^2 * shift p ≤ p^2 * shift r)
def test (q : ℕ) := below (large q) (shift q * 10) q base 0 (q^3)

def space (n : ℕ) (l : List ℕ) : ℕ := (l.map (width n)).prod

def fits (n : ℕ) (l : List ℕ) (a b m : ℕ) : Prop :=
  a * space n l ≤ m * value n l ∧ m * value n l < b * space n l

variable {n p a b m : ℕ} {l ps : List ℕ}

theorem space_pos (n : ℕ) (l : List ℕ) : 0 < space n l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons p l ih => exact Nat.mul_pos (width_pos n p) ih

theorem square (hp : 37 ≤ p) : shift p * 10 ≤ p^2 := by
  by_cases ht : p < 100
  · have := shift_le_hundred ht
    nlinarith
  · have := shift_le (by omega : 0 < p)
    nlinarith

theorem growing (hp : 37 ≤ p) (he : good n p) : width n p ≤ p^(n.factorization p) := by
  have ht := Weight.frequent (.inl rfl) he.1 he.2.1
  have h' : p ∉ Weight.small 2 := by simp [Weight.small]; omega
  simpa only [width, Weight.top, Weight.bot, if_neg h', mul_one] using ht

theorem triple (hp : 37 ≤ p) (he : 3 ≤ n.factorization p) :
    50 * width n p ≤ p^(n.factorization p) := by
  have ht := Weight.exp_cover (.inr rfl) (by omega : 2 ≤ p) he
  have hu : 50 * (shift p * 10) ≤ p^3 := by
    by_cases ht : p < 100
    · have h₁ := shift_le_hundred ht
      have h₂ := Nat.pow_le_pow_left hp 3
      omega
    · have h₁ := shift_le (by omega : 0 < p)
      have h₂ := Nat.pow_le_pow_left (by omega : 100 ≤ p) 2
      rw [pow_succ]
      nlinarith
  calc
    _ ≤ 50 * (shift p * (10 * p^(n.factorization p-3))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht)
    _ = p^(n.factorization p-3) * (50 * (shift p * 10)) := by ac_rfl
    _ ≤ p^(n.factorization p-3) * p^3 := Nat.mul_le_mul_left _ hu
    _ = _ := Nat.pow_sub_mul_pow _ he

theorem lower (hg : ∀ p ∈ l, good n p) (hl : ∀ p ∈ l, 37 ≤ p) :
    space n l ≤ value n l :=
  List.prod_le_prod' (fun p hp => growing (hl p hp) (hg p hp))

-- Either a cube is present or even taking all available squares is
-- enough to bound the product of the remaining weights from above.
theorem upper (hs : l.Sublist ps) (hg : ∀ p ∈ l, good n p) (hl : ∀ p ∈ ps, 37 ≤ p) :
    50 * space n l ≤ value n l ∨ value n l * sw ps ≤ space n l * sq ps := by
  induction hs with
  | slnil => right; simp [value, space, sq, sw]
  | @cons l r p h ih =>
    rcases ih hg (fun q hq => hl q (List.mem_cons_of_mem _ hq)) with ht | ht
    · exact Or.inl ht
    · right
      have h' := Nat.mul_le_mul (square (hl p (List.mem_cons_self ..))) ht
      rw [mul_left_comm, mul_left_comm (p^2)] at h'
      exact h'
  | @cons_cons l r p h ih =>
    have hp := hg p (List.mem_cons_self ..)
    have h37 := hl p (List.mem_cons_self ..)
    have hg' : ∀ q ∈ l, good n q := fun q hq => hg q (List.mem_cons_of_mem p hq)
    have hl' : ∀ q ∈ r, 37 ≤ q := fun q hq => hl q (List.mem_cons_of_mem p hq)
    have hv : value n (p :: l) = p^(n.factorization p) * value n l := rfl
    have hw : space n (p :: l) = width n p * space n l := rfl
    rw [hv, hw]
    rcases ih hg' hl' with ht | ht
    · left
      rw [mul_left_comm]
      exact Nat.mul_le_mul (growing h37 hp) ht
    · by_cases he : n.factorization p = 2
      · right
        rw [width, he, shift_digit (by decide : 0 < 2) (by decide)]
        change p^2 * value n l * (shift p * 10 * sw r) ≤
          shift p * 10 * space n l * (p^2 * sq r)
        rw [mul_mul_mul_comm, mul_mul_mul_comm (shift p * 10), mul_comm (p^2)]
        exact Nat.mul_le_mul_left _ ht
      · left
        rw [← mul_assoc]
        have := hp.2.1
        exact Nat.mul_le_mul (triple h37 (by omega))
          (lower hg' (fun q hq => hl' q (h.subset hq)))

theorem room (hg : ∀ p ∈ l, good n p) (hl : ∀ p ∈ l, 37 ≤ p)
    (hf : fits n l a b m) : m < b := by
  exact (Nat.mul_lt_mul_right (space_pos n l)).mp
    ((Nat.mul_le_mul_left _ (lower hg hl)).trans_lt hf.2)

theorem under_fifty (hf : fits n l a b m) (hb : b ≤ 50*m) :
    ¬ 50 * space n l ≤ value n l := by
  intro h
  apply hf.2.not_ge
  exact (Nat.mul_le_mul_right _ hb).trans (by
    rw [mul_comm 50 m, mul_assoc]; exact Nat.mul_le_mul_left m h)

theorem reachable (hs : l.Sublist ps) (hg : ∀ p ∈ l, good n p)
    (hl : ∀ p ∈ ps, 37 ≤ p) (hf : fits n l a b m) (hb : b ≤ 50*m) :
    a * sw ps ≤ m * sq ps := by
  have h := (upper hs hg hl).resolve_left (under_fifty hf hb)
  apply Nat.le_of_mul_le_mul_right _ (space_pos n l)
  calc
    _ = a * space n l * sw ps := by ac_rfl
    _ ≤ m * value n l * sw ps := Nat.mul_le_mul_right _ hf.1
    _ ≤ m * sq ps * space n l := by
      rw [mul_assoc, mul_assoc, mul_comm (sq ps)]
      exact Nat.mul_le_mul_left m h

theorem peel (h : fits n (p :: l) a b m) :
    fits n l (a * width n p) (b * width n p) (m*p^(n.factorization p)) := by
  unfold fits space value at *
  simpa only [List.map_cons, List.prod_cons, mul_assoc] using h

theorem at_least_square (hg : good n p) (hl : ∀ q ∈ l, 37 ≤ q)
    (he : ∀ q ∈ l, good n q) (hf : fits n (p :: l) a b m) :
    m*p^2 < b*(shift p * 10) := by
  have h := room he hl (peel hf)
  have ht := Weight.exp_cover (.inl rfl) hg.1.two_le hg.2.1
  apply (Nat.mul_lt_mul_right (pow_pos hg.1.pos (n.factorization p - 2))).mp
  rw [mul_assoc, mul_comm (p^2), Nat.pow_sub_mul_pow _ hg.2.1]
  exact h.trans_le (by
    rw [width, mul_assoc b, mul_assoc (shift p)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht))

theorem descend {r : List ℕ} (hs : l.Sublist (p :: r)) (hg : ∀ q ∈ l, good n q)
    (hl : ∀ q ∈ p :: r, 37 ≤ q) (hf : fits n l a b m)
    (check : above (p :: r) a b m = true) :
    above r a b m = true ∧
    (if b*(shift p*10) ≤ m*p^2 then true
     else if b ≤ 50*m then above r (a*(shift p*10)) (b*(shift p*10)) (m*p^2)
     else (List.range 25).all fun i =>
       let w := shift p * shift (i+2)
       above r (a*w) (b*w) (m*p^(i+2))) = true := by
  have hb := room hg (fun q hq => hl q (hs.subset hq)) hf
  have hc : ¬ (b ≤ 50*m ∧ m * sq (p::r) < a * sw (p::r)) :=
    fun h => h.2.not_ge (reachable hs hg hl hf h.1)
  rw [above, if_neg hb.not_ge, if_neg hc] at check
  split at check
  · contradiction
  · simp only [Bool.and_eq_true] at check
    exact check

theorem above_sound (hs : l.Sublist ps) (hg : ∀ p ∈ l, good n p)
    (hl : ∀ p ∈ ps, 37 ≤ p) (hf : fits n l a b m) (ht : above ps a b m = true) : False := by
  induction hs generalizing a b m with
  | slnil =>
    simp only [above, decide_eq_true_eq] at ht
    simp only [fits, space, value, List.map_nil, List.prod_nil, mul_one] at hf
    omega
  | @cons l r p h ih =>
    exact ih hg (fun q hq => hl q (List.mem_cons_of_mem _ hq)) hf
      (descend (h.cons p) hg hl hf ht).1
  | @cons_cons l r p h ih =>
    have hp := hg p (List.mem_cons_self ..)
    have h37 := hl p (List.mem_cons_self ..)
    have hg' : ∀ q ∈ l, good n q := fun q hq => hg q (List.mem_cons_of_mem p hq)
    have hl' : ∀ q ∈ r, 37 ≤ q := fun q hq => hl q (List.mem_cons_of_mem p hq)
    have hc := (descend (h.cons_cons p) hg hl hf ht).2
    have hb := at_least_square hp (fun q hq => hl' q (h.subset hq)) hg' hf
    rw [if_neg hb.not_ge] at hc
    apply ih hg' hl' (peel hf)
    split at hc
    · rename_i hm
      have he : n.factorization p = 2 := by
        by_contra hne
        have h₂ := hp.2.1
        have ht := triple h37 (by omega : 3 ≤ n.factorization p)
        have hv := lower hg' (fun q hq => hl' q (h.subset hq))
        apply under_fifty hf hm
        change 50 * (width n p * space n l) ≤ p^(n.factorization p) * value n l
        rw [← mul_assoc]
        exact Nat.mul_le_mul ht hv
      rwa [width, he, shift_digit (by decide : 0 < 2) (by decide)]
    · have h₁ := hp.2.1
      have h₂ := hp.2.2
      have hz := List.all_eq_true.mp hc (n.factorization p - 2) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel h₁] at hz
      exact hz

def fill (n : ℕ) (l : List ℕ) (a : ℕ) : ℕ :=
  (l.flatMap fun p => [p,n.factorization p]).foldl concatenateNats a

def window (n : ℕ) (s l : List ℕ) (d a m : ℕ) : Prop :=
  fits n l (fill n s a*d) ((fill n s a+1)*d) (m * value n s)

variable {s r : List ℕ} {d : ℕ}

theorem prefix_limit (hs : s.Sublist ps) (hg : ∀ p ∈ s, good n p)
    (he : ∀ p ∈ l, good n p) (hl : ∀ p ∈ l, 37 ≤ p) (hf : window n s l d a m) :
    m * cost ps < (a+1)*d*units ps := by
  have h₁ : m * value n s < (fill n s a+1)*d := room he hl hf
  have h₂ : fill n s a + 1 ≤ (a + 1)*space n s := blocks_lt n s a
  have h₃ := Nat.mul_lt_mul_of_pos_right
    (h₁.trans_le (Nat.mul_le_mul_right d h₂)) (units_pos ps)
  apply (Nat.mul_lt_mul_right (space_pos n s)).mp
  calc
    _ = m * (space n s * cost ps) := by ac_rfl
    _ ≤ m * (value n s * units ps) := Nat.mul_le_mul_left m (cover hs hg)
    _ = m * value n s * units ps := (mul_assoc ..).symm
    _ < (a+1)*d*units ps * space n s := h₃.trans_eq (by ac_rfl)

theorem small_or_expensive (hs : s.Sublist ps) (hps : ps ⊆ base)
    (hg : ∀ p ∈ s, good n p) :
    (∀ p ∈ s, n.factorization p ≤ 7) ∨ 500 * (space n s * cost ps) ≤ value n s * units ps := by
  induction hs with
  | slnil => left; simp
  | @cons s t p h ih =>
    rcases ih (fun q hq => hps (List.mem_cons_of_mem _ hq)) hg with ht | ht
    · exact Or.inl ht
    · right
      rw [show cost (p :: t) = Weight.bot 2 p * cost t from rfl,
        show units (p :: t) = Weight.top 2 p * units t from rfl]
      rw [mul_left_comm (space n s), mul_left_comm (value n s), mul_left_comm 500]
      exact Nat.mul_le_mul (Weight.saving (.inl rfl) p) ht
  | @cons_cons s t p h ih =>
    have hp := hg p (List.mem_cons_self ..)
    have hg' : ∀ q ∈ s, good n q := fun q hq => hg q (List.mem_cons_of_mem p hq)
    have hu : t ⊆ base := fun q hq => hps (List.mem_cons_of_mem _ hq)
    by_cases he : n.factorization p ≤ 7
    · rcases ih hu hg' with ht | ht
      · left; simpa using And.intro he ht
      · right
        change 500 * (width n p * space n s * (Weight.bot 2 p * cost t)) ≤
          p^(n.factorization p) * value n s * (Weight.top 2 p * units t)
        rw [mul_mul_mul_comm, mul_mul_mul_comm (p^(n.factorization p)), mul_left_comm]
        exact Nat.mul_le_mul (Weight.frequent (.inl rfl) hp.1 hp.2.1) ht
    · right
      have hc : ∀ q ∈ base, ∀ i : Fin 27, 8 ≤ i.val →
          500 * (shift q * shift i.val * Weight.bot 2 q) ≤ q^i.val * Weight.top 2 q := by
        decide +kernel
      have hx := hc p (hps (List.mem_cons_self ..)) ⟨n.factorization p,Nat.lt_succ_of_le hp.2.2⟩
        (by change 8 ≤ n.factorization p; omega)
      change 500 * (width n p * space n s * (Weight.bot 2 p * cost t)) ≤
        p^(n.factorization p) * value n s * (Weight.top 2 p * units t)
      rw [mul_mul_mul_comm, mul_mul_mul_comm (p^(n.factorization p)), ← mul_assoc]
      exact Nat.mul_le_mul hx (cover h hg')

theorem seven {q : ℕ} (hb : 37 ≤ q) (ht : n.factorization q = 3)
    (hs : s.Sublist base) (hg : ∀ p ∈ s, good n p)
    (hu : ∀ p ∈ l, good n p) (hl : ∀ p ∈ l, 37 ≤ p)
    (hf : window n s l (shift q * 10) 0 (q^3)) : ∀ p ∈ s, n.factorization p ≤ 7 := by
  apply (small_or_expensive hs (fun _ h => h) hg).resolve_right
  intro h
  have hq := triple hb (show 3 ≤ n.factorization q by omega)
  rw [width, ht, shift_digit (by decide : 0 < 3) (by decide)] at hq
  have hr := room hu hl hf
  have h₁ : fill n s 0 + 1 ≤ space n s := by
    apply Nat.succ_le_of_lt
    simpa only [fill,space,zero_add,one_mul] using (blocks_lt n s 0)
  have h₂ : units base ≤ 25000 * cost base := by decide +kernel
  have h₃ := Nat.mul_lt_mul_of_pos_right (hr.trans_le (Nat.mul_le_mul_right _ h₁)) (units_pos base)
  apply h₃.not_ge
  calc
    _ ≤ space n s * (shift q * 10) * (25000 * cost base) := Nat.mul_le_mul_left _ h₂
    _ = (50 * (shift q * 10)) * (500 * (space n s * cost base)) := by ring
    _ ≤ q^3 * (value n s * units base) := Nat.mul_le_mul hq h
    _ = _ := (mul_assoc ..).symm

theorem squares (hg : ∀ p ∈ l, good n p) (hl : ∀ p ∈ l, 37 ≤ p) :
    (∃ t, value n l = t^2) ∨ 50 * space n l ≤ value n l := by
  induction l with
  | nil => exact Or.inl ⟨1,rfl⟩
  | cons p l ih =>
    have hp := hg p (List.mem_cons_self ..)
    have h₁ := hl p (List.mem_cons_self ..)
    have hg' : ∀ q ∈ l, good n q := fun q hq => hg q (List.mem_cons_of_mem p hq)
    have hl' : ∀ q ∈ l, 37 ≤ q := fun q hq => hl q (List.mem_cons_of_mem p hq)
    change (∃ t, p^(n.factorization p) * value n l = t^2) ∨
      50 * (width n p * space n l) ≤ p^(n.factorization p) * value n l
    by_cases he : n.factorization p = 2
    · rcases ih hg' hl' with ⟨t,h⟩ | h
      · exact Or.inl ⟨p*t,by rw [he,h,mul_pow]⟩
      · right
        rw [mul_left_comm]
        exact Nat.mul_le_mul (growing h₁ hp) h
    · right
      rw [← mul_assoc]
      have := hp.2.1
      exact Nat.mul_le_mul (triple h₁ (by omega)) (lower hg' hl')

theorem forty {t q : ℕ} (h : m*t^2 % 40 = (10*q+3)%40) :
    (10*q+3)%40 = m%40 ∨ (10*q+3)%40 = 9*m%40 := by
  have ht : ∀ x y : Fin 40, (x.val*y.val^2%40)%10 = 3 →
      x.val*y.val^2%40 = x.val ∨ x.val*y.val^2%40 = 9*x.val%40 := by decide +kernel
  have hx := ht ⟨m%40,Nat.mod_lt _ (by decide)⟩ ⟨t%40,Nat.mod_lt _ (by decide)⟩
  dsimp only at hx
  have h₁ : m%40*(t%40)^2%40 = m*t^2%40 :=
    (Nat.mod_modEq m 40).mul ((Nat.mod_modEq t 40).pow 2)
  have h₂ : 9*(m%40)%40 = 9*m%40 := (Nat.mod_modEq m 40).mul_left 9
  rw [h₁,h,h₂] at hx
  exact hx (by omega)

theorem below_sound {q : ℕ} (hs : s.Sublist ps) (hg : ∀ p ∈ s, good n p)
    (hu : l.Sublist r) (he : ∀ p ∈ l, good n p) (hl : ∀ p ∈ r, 37 ≤ p)
    (hf : window n s l d a m) (hs' : ∀ p ∈ s, n.factorization p ≤ 7)
    (hz : m*value n s*value n l%40 = (10*q+3)%40)
    (ht : below r d q ps a m = true) : False := by
  have hl' : ∀ p ∈ l, 37 ≤ p := fun p hp => hl p (hu.subset hp)
  induction hs generalizing a m with
  | slnil =>
    simp only [window, fill, List.flatMap_nil, List.foldl_nil, value, List.map_nil, List.prod_nil,
      mul_one] at hf
    have hc : ¬ ((a+1)*d ≤ 50*m ∧ (10*q+3)%40 ≠ m%40 ∧ (10*q+3)%40 ≠ 9*m%40) := by
      rintro ⟨h,h₁,h₂⟩
      obtain ⟨t,h₃⟩ := (squares he hl').resolve_right (under_fifty hf h)
      rw [show value n [] = 1 from rfl, mul_one,h₃] at hz
      exact (forty hz).elim h₁ h₂
    rw [below, if_neg (room he hl' hf).not_ge, if_neg hc] at ht
    exact above_sound hu he hl hf ht
  | @cons s t p h ih =>
    have hc := prefix_limit (h.cons p) hg he hl' hf
    rw [below, if_neg hc.not_ge, Bool.and_eq_true] at ht
    exact ih hg hf hs' hz ht.1
  | @cons_cons s t p h ih =>
    have hc := prefix_limit (h.cons_cons p) hg he hl' hf
    rw [below, if_neg hc.not_ge, Bool.and_eq_true] at ht
    have hp := hg p (List.mem_cons_self ..)
    have h₁ := hp.2.1
    have h₂ := hs' p (List.mem_cons_self ..)
    have hw := List.all_eq_true.mp ht.2 (n.factorization p - 2) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel h₁] at hw
    apply ih (fun q hq => hg q (List.mem_cons_of_mem p hq)) _
      (fun q hq => hs' q (List.mem_cons_of_mem p hq)) _ hw
    · simp only [window, fill, value, List.map_cons, List.prod_cons, List.flatMap_cons,
        List.foldl_append, List.foldl_cons, List.foldl_nil, mul_assoc] at hf ⊢
      unfold concatenateNats at hf
      change fits n l _ _ _ at hf
      have hu' : 10 ^ (Nat.digits 10 (n.factorization p)).length = 10 :=
        shift_digit (by omega) (by omega)
      rw [hu'] at hf
      exact hf
    · rw [show value n (p :: s) = p^(n.factorization p) * value n s from rfl, ← mul_assoc m] at hz
      exact hz

theorem fill_lower (n : ℕ) (l : List ℕ) (a : ℕ) : a * space n l ≤ fill n l a := by
  induction l generalizing a with
  | nil => simp [space, fill]
  | cons p l ih =>
    simp only [fill, List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine le_trans ?_ (ih _)
    change a * (width n p * space n l) ≤ _
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    change a * (shift p * shift (n.factorization p)) ≤
      (a * shift p + p) * shift (n.factorization p) + n.factorization p
    rw [← mul_assoc, add_mul]
    omega

theorem actual {q : ℕ} (hn : 2 ≤ n) (ha : OeisA67599.a n = n)
    (hd : n.primeFactorsList.dedup = (s ++ l) ++ [q]) (hb : n.factorization q = 3) :
    window n s l (shift q * 10) 0 (q^3) := by
  obtain ⟨hx,hy⟩ := Tail.suffix hn ha hd
  rw [hb] at hx hy
  have hv : n = q^3 * value n s * value n l := by
    refine hx.trans ?_
    simp only [value, List.map_append, List.prod_append]
    ac_rfl
  have hw : n = fill n l (fill n s 0) * (shift q * 10) + block q 3 := by
    refine hy.trans ?_
    simp only [code, fill, block, shift_digit (by decide : 0 < 3) (by decide), List.flatMap_append,
      List.foldl_append]
    ring
  have hd' := block_lt q 3
  rw [shift_digit (by decide : 0 < 3) (by decide)] at hd'
  have hu : fill n l (fill n s 0) + 1 ≤ (fill n s 0 + 1) * space n l := blocks_lt n l _
  unfold window fits
  constructor
  · rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ (fill_lower n l (fill n s 0))).trans
      ((Nat.le_add_right _ (block q 3)).trans_eq (hw.symm.trans hv))
  · rw [mul_right_comm (fill n s 0 + 1)]
    refine lt_of_eq_of_lt (hv.symm.trans hw) ?_
    exact (Nat.add_lt_add_left hd' _).trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hu)

theorem split_list {l : List ℕ} (hl : l.Pairwise (· < ·)) :
    ∃ s r, l = s ++ r ∧ (∀ p ∈ s, p < 37) ∧ (∀ p ∈ r, 37 ≤ p) := by
  induction l with
  | nil => exact ⟨[], [], rfl, by simp⟩
  | cons p l ih =>
    rw [List.pairwise_cons] at hl
    by_cases hp : p < 37
    · obtain ⟨s,r,h,hs,hr⟩ := ih hl.2
      exact ⟨p::s,r,by simp [h],by simpa using And.intro hp hs,hr⟩
    · refine ⟨[],p::l,rfl,by simp,?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · omega
      · have := hl.1 q hq
        omega

def safe (q : ℕ) : Bool := if q < 37 then accepts q 3 else test q

-- When q^3 alone costs at least 10000, even the choice of the first
-- prime (three or larger) forces the high part to be empty.
theorem large_case {q : ℕ} (hq : 500 ≤ q) : safe q = true := by
  have hq' : 10000*(shift q * 10) ≤ q^3 := by
    by_cases h : q < 1000
    · have he := (Nat.digits_length_le_iff (b := 10) (k := 3) (by decide) q).mpr h
      have hs : shift q ≤ 10^3 := Nat.pow_le_pow_right (by decide) he
      have := Nat.pow_le_pow_left hq 3
      omega
    · have := shift_le (by omega : 0 < q)
      have he := Nat.pow_le_pow_left (by omega : 1000 ≤ q) 2
      rw [pow_succ]
      nlinarith
  let t := [7,11,13,17,19,23,29,31]
  have aux (c x : ℕ) (hh : (c+1)*units t ≤ 10000*x*cost t) :
      below (large q) (shift q*10) q t c (q^3*x) = true := by
    have le : (c+1)*(shift q*10)*units t ≤ q^3*x*cost t := by
      calc
        _ = (shift q*10)*((c+1)*units t) := by ac_rfl
        _ ≤ (shift q*10)*(10000*x*cost t) := Nat.mul_le_mul_left _ hh
        _ = 10000*(shift q*10)*x*cost t := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq')
    unfold t at le ⊢
    rw [below, if_pos le]
  rw [safe, if_neg (by omega), test]
  change below (large q) (shift q*10) q (3 :: t) 0 (q^3) = true
  rw [below]
  split
  · rfl
  rw [Bool.and_eq_true]
  constructor
  · simpa only [mul_one] using aux 0 1 (by unfold t; decide +kernel)
  · have hh : ∀ i : Fin 6, ((0*shift 3+3)*10+(i.val+2)+1)*units t ≤
        10000*3^(i.val+2)*cost t := by unfold t; decide +kernel
    apply List.all_eq_true.mpr
    intro j hj
    exact aux _ _ (hh ⟨j,List.mem_range.mp hj⟩)

theorem impossible {q : ℕ} (hn : 2 ≤ n) (ha : OeisA67599.a n = n)
    (hr : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p)
    (hd : n.primeFactorsList.dedup = l ++ [q]) (ht : n.factorization q = 3)
    (hcheck : ∀ p, p < 500 → p.Prime → safe p = true) : False := by
  have hf : few n 2 = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
    fun p hp => not_lt.mpr (hr p hp))
  have hm (p : ℕ) : p ∈ n.primeFactors ↔ p ∈ l ∨ p = q := by
    rw [Nat.primeFactors, List.mem_toFinset, ← List.mem_dedup, hd]
    simp
  have hq := Nat.prime_of_mem_primeFactors ((hm q).mpr (.inr rfl))
  have hg : ∀ p ∈ l, good n p := by
    intro p hp
    have h := (hm p).mpr (.inl hp)
    have hb := (repeated_bound hn ha h (hr p h)).2
    rw [hf, mul_zero, add_zero] at hb
    exact ⟨Nat.prime_of_mem_primeFactors h,hr p h,hb⟩
  by_cases h₀ : q < 37
  · have hc := hcheck q (by omega) hq
    rw [safe, if_pos h₀] at hc
    exact ruled_out hn ha hd hg (by rwa [ht])
  have hsort : n.primeFactorsList.dedup.SortedLE := List.sortedLE_iff_pairwise.mpr
    ((Nat.primeFactorsList_sorted n).pairwise.sublist (List.dedup_sublist _))
  have ho := (hsort.sortedLT_of_nodup (List.nodup_dedup _)).pairwise
  rw [hd, List.pairwise_append] at ho
  obtain ⟨s,u,h,hs,hu⟩ := split_list ho.1
  subst l
  have hc := compatible hn ha hd
  rw [ht] at hc
  have hsub : s.Sublist base := by
    apply Cube.ordered_sublist (List.pairwise_append.mp ho.1).1 (by decide +kernel)
    intro p hp
    have h₁ := List.mem_filter.mp (hc.subset (List.mem_append_left _ hp))
    have h₂ := of_decide_eq_true h₁.2
    have h₃ : ∀ i : Fin 37, i.val.Prime → (i.val = 2 → 2 ∣ 3) →
        (i.val = 5 → 5 ∣ 3) → i.val ∈ base := by decide +kernel
    exact h₃ ⟨p,hs p hp⟩ h₂.1 h₂.2.1 h₂.2.2
  have hl : u ⊆ large q := by
    intro p hp
    rw [large, List.mem_insertionSort]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (ho.2.2 _ (List.mem_append_right _ hp) q
      (by simp)), decide_eq_true ⟨hu p hp, (hg p (List.mem_append_right _ hp)).1⟩⟩
  have hd' : u.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    exact (List.pairwise_append.mp ho.1).2.1.imp (fun h => ne_of_lt h)
  obtain ⟨v,hv,hv'⟩ := List.subperm_of_subset hd' hl
  have hw := actual hn ha hd ht
  have hb : 37 ≤ q := by omega
  have hs' := seven hb ht hsub
    (fun p hp => hg p (List.mem_append_left _ hp))
    (fun p hp => hg p (List.mem_append_right _ hp)) hu hw
  have h₁ : safe q = true := if h : q < 500 then hcheck q h hq else large_case (by omega)
  rw [safe, if_neg h₀, test] at h₁
  apply below_sound hsub (fun p hp => hg p (List.mem_append_left _ hp)) hv'
      (fun p hp => hg p (List.mem_append_right _ (hv.subset hp))) _ _ hs' _ h₁
  · intro p hp
    rw [large, List.mem_insertionSort] at hp
    exact (of_decide_eq_true (List.mem_filter.mp hp).2).1
  · unfold window fits space value at hw ⊢
    rwa [(hv.map (width n)).prod_eq, (hv.map (fun p => p^(n.factorization p))).prod_eq]
  · obtain ⟨hy,hz⟩ := Tail.suffix hn ha hd
    rw [ht] at hy hz
    rw [shift_digit (by decide : 0 < 3) (by decide)] at hz
    have hdvd : 100 ∣ shift q :=
      Nat.pow_dvd_pow 10 ((Nat.lt_digits_length_iff (b := 10) (k := 1) (by decide) q).mpr
        (by omega))
    have hh : q^3 * value n s * value n v = n := by
      refine Eq.trans ?_ hy.symm
      simp only [value, List.map_append, List.prod_append,
        (hv.map (fun p => p^(n.factorization p))).prod_eq]
      ac_rfl
    rw [hh,hz]
    obtain ⟨k,hk⟩ := hdvd
    rw [hk]
    have hc : 100 ∣ code n (s ++ u) * (100 * k) :=
      dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    obtain ⟨t,ht'⟩ := hc
    rw [ht']
    omega

private def Covers (lo hi : ℕ) : Prop :=
  ∀ q, lo ≤ q → q < hi → q.Prime → safe q = true

private theorem checked {lo hi : ℕ}
    (h : (List.range (hi-lo)).all (fun i => !decide (lo+i).Prime || safe (lo+i)) = true) :
    Covers lo hi := by
  intro q h₁ h₂ hp
  have ht := List.all_eq_true.mp h (q-lo) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le h₁] at ht
  simpa only [decide_eq_true hp, Bool.not_true, Bool.false_or] using ht

private theorem join {u v w : ℕ} (h₁ : Covers u v) (h₂ : Covers v w) : Covers u w := by
  intro q hl hr hp
  rcases lt_or_ge q v with h | h
  · exact h₁ q hl h hp
  · exact h₂ q h hr hp

-- Individual kernel checks keep peak memory bounded. The numerical
-- cost peaks near q = 150 because several small weights exceed one only slightly.
section
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option Elab.async false

private theorem r0 : Covers 0 37 := checked (by decide +kernel)
private theorem r37 : Covers 37 41 := checked (by decide +kernel)
private theorem r41 : Covers 41 47 := checked (by decide +kernel)
private theorem r47 : Covers 47 53 := checked (by decide +kernel)
private theorem r53 : Covers 53 59 := checked (by decide +kernel)
private theorem r59 : Covers 59 67 := checked (by decide +kernel)
private theorem r67 : Covers 67 101 := checked (by decide +kernel)
private theorem r101 : Covers 101 103 := checked (by decide +kernel)
private theorem r103 : Covers 103 107 := checked (by decide +kernel)
private theorem r107 : Covers 107 109 := checked (by decide +kernel)
private theorem r109 : Covers 109 113 := checked (by decide +kernel)
private theorem r113 : Covers 113 127 := checked (by decide +kernel)
private theorem r127 : Covers 127 131 := checked (by decide +kernel)
private theorem r131 : Covers 131 137 := checked (by decide +kernel)
private theorem r137 : Covers 137 139 := checked (by decide +kernel)
private theorem r139 : Covers 139 149 := checked (by decide +kernel)
private theorem r149 : Covers 149 157 := checked (by decide +kernel)
private theorem r157 : Covers 157 163 := checked (by decide +kernel)
private theorem r163 : Covers 163 173 := checked (by decide +kernel)
private theorem r173 : Covers 173 179 := checked (by decide +kernel)
private theorem r179 : Covers 179 191 := checked (by decide +kernel)
private theorem r191 : Covers 191 197 := checked (by decide +kernel)
private theorem r197 : Covers 197 199 := checked (by decide +kernel)
private theorem r199 : Covers 199 223 := checked (by decide +kernel)
private theorem r223 : Covers 223 251 := checked (by decide +kernel)
private theorem r251 : Covers 251 281 := checked (by decide +kernel)
private theorem r281 : Covers 281 313 := checked (by decide +kernel)
private theorem r313 : Covers 313 353 := checked (by decide +kernel)
private theorem r353 : Covers 353 401 := checked (by decide +kernel)
private theorem r401 : Covers 401 451 := checked (by decide +kernel)
private theorem r451 : Covers 451 500 := checked (by decide +kernel)

end

private theorem checked_all : Covers 0 500 :=
  (join (join (join (join r0 (join r37 r41)) (join (join r47 r53) (join r59 r67))) (join
    (join (join r101 r103) (join r107 r109)) (join (join r113 r127) (join r131 r137))))
    (join (join (join (join r139 r149) (join r157 r163)) (join (join r173 r179) (join r191
    r197))) (join (join (join r199 r223) (join r251 r281)) (join (join r313 r353) (join
    r401 r451)))))

theorem no_three {n q : ℕ} {l : List ℕ} (hn : 2 ≤ n) (ha : OeisA67599.a n = n)
    (hr : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p)
    (hd : n.primeFactorsList.dedup = l ++ [q]) : n.factorization q ≠ 3 := by
  exact fun h => impossible hn ha hr hd h (fun p => checked_all p (Nat.zero_le p))

end DecimalFixedPoint.Odd

namespace DecimalFixedPoint

open OeisA67599

/-- Every powerful fixed point would end in two. Equivalently a fixed point
ending in another digit must have at least one exponent equal to one. -/
theorem powerful_ends_two {n : ℕ} (hn : 2 ≤ n) (ha : a n = n)
    (hr : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p) :
    n % 10 = 2 ∧ ∃ q ∈ n.primeFactors, (∀ p ∈ n.primeFactors, p ≤ q) ∧ n.factorization q = 2 := by
  obtain ⟨l,q,hd⟩ := Tail.split_factors hn
  have hb := (Tail.last hn ha hd hr).resolve_right (Odd.no_three hn ha hr hd)
  have h₁ := (Tail.suffix hn ha hd).2
  rw [hb, shift_digit (by decide : 0 < 2) (by decide)] at h₁
  have h₂ : n % 10 = 2 := by omega
  obtain ⟨r,hr',hm,_,ht⟩ := powerful_last hn ha hr
  exact ⟨h₂,r,hr',hm,ht.symm.trans h₂⟩

end DecimalFixedPoint
