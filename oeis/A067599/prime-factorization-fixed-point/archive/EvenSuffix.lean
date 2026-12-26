import EvenCost
import EvenLimit

/-!
# Soundness of the large-prime search

After processing the primes below 37, all block costs are at least one.
Carry two necessary lower bounds for the remaining length. The first is
used when a block has exponent at least three, the second for a suffix
consisting exclusively of squares.
-/

namespace DecimalFixedPoint.Even

open DecimalFixedPoint.Odd
open Tail

def regular (n p : ℕ) : Prop :=
  good n p ∧ 37 ≤ p ∧ p < 250000000 ∧ n.factorization p < 10

def cube (n : ℕ) (l : List ℕ) : Prop := ∃ p ∈ l, 3 ≤ n.factorization p

structure Fits (n : ℕ) (l : List ℕ) (a m : ℕ) : Prop where
  eqn : m * value n l = fill n l a
  digit : (m * value n l) % 10 = 2
  reg : ∀ p ∈ l, regular n p

structure Limits (n : ℕ) (l : List ℕ) (k s : ℕ) : Prop where
  higher : cube n l → k ≤ len l
  squares : ¬cube n l → s ≤ len l

variable {n p a m k s r : ℕ} {l : List ℕ} {gs : List Gate}

theorem odd_value (hr : ∀ p ∈ l, regular n p) : value n l % 2 = 1 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨hg,hp,_⟩ := hr p (by simp)
    have ho : p % 2 = 1 := hg.1.eq_two_or_odd.resolve_left (by omega)
    have ht := ih (fun q hq => hr q (List.mem_cons_of_mem _ hq))
    change (p^(n.factorization p)*value n l)%2 = 1
    rw [Nat.mul_mod, Nat.pow_mod, ho, one_pow, ht]
    decide

theorem places (hr : ∀ p ∈ l, regular n p) : space n l = 10^len l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨hg,_,_,he⟩ := hr p (by simp)
    have hpos := hg.2.1
    change shift p * shift (n.factorization p) * space n l = _
    rw [shift_digit (by omega) he, ih (fun q hq => hr q (List.mem_cons_of_mem _ hq)),
      len_cons, pow_add, span, pow_succ]
    rfl

theorem at_least (hr : ∀ p ∈ l, regular n p) : sq l ≤ value n l :=
  List.prod_le_prod' fun p hp =>
    Nat.pow_le_pow_right (hr p hp).1.1.pos (hr p hp).1.2.1

theorem extra (hr : ∀ p ∈ l, regular n p) (hb : cube n l)
    (hl : ∀ p ∈ l, r ≤ p) : r * sq l ≤ value n l := by
  induction l with
  | nil => simp [cube] at hb
  | cons p l ih =>
    have hr' (q : ℕ) (h : q ∈ l) := hr q (List.mem_cons_of_mem p h)
    have hg := (hr p (by simp)).1
    change r*(p^2*sq l) ≤ p^(n.factorization p)*value n l
    have hw := hl p (by simp)
    obtain ⟨q,hq,he⟩ := hb
    rcases List.mem_cons.mp hq with rfl|h
    · rw [← mul_assoc]
      apply Nat.mul_le_mul _ (at_least hr')
      apply le_trans (Nat.mul_le_mul_right _ hw)
      rw [← pow_succ']
      exact Nat.pow_le_pow_right hg.1.pos he
    · rw [mul_left_comm]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hg.1.pos hg.2.1)
        (ih hr' ⟨q,h,he⟩ (fun t ht => hl t (List.mem_cons_of_mem _ ht)))

theorem square_value (hr : ∀ p ∈ l, regular n p) (hb : ¬cube n l) :
    ∃ x, value n l = x*x := by
  induction l with
  | nil => exact ⟨1,rfl⟩
  | cons p l ih =>
    have h₂ := (hr p (by simp)).1.2.1
    have he : n.factorization p = 2 := by
      by_contra! h
      exact hb ⟨p,by simp,by omega⟩
    obtain ⟨x,hx⟩ := ih (fun q hq => hr q (List.mem_cons_of_mem _ hq))
      (fun ⟨q,h,e⟩ => hb ⟨q,List.mem_cons_of_mem _ h,e⟩)
    refine ⟨p*x, ?_⟩
    change p^(n.factorization p)*value n l = _
    rw [hx,he,pow_two,mul_mul_mul_comm]

theorem Fits.band (h : Fits n l a m) : fits n l a (a+1) m := by
  rw [fits,h.eqn]
  exact ⟨fill_lower ..,blocks_lt ..⟩

theorem Fits.room (h : Fits n l a m) : m < a+1 :=
  Odd.room (fun p hp => (h.reg p hp).1) (fun p hp => (h.reg p hp).2.1) h.band

theorem Fits.interval (h : Fits n l a m) (hl : l ≠ []) :
    Interval a m (value n l) (len l) := by
  have ⟨hx,hy⟩ := h.band
  rw [places h.reg] at hx hy
  refine ⟨lt_of_le_of_ne hx ?_, hy, odd_value h.reg, h.digit⟩
  intro he
  have hh : 0 < len l := by
    cases l with
    | nil => contradiction
    | cons p l => rw [len_cons, span]; omega
  have ht := h.digit
  rw [← he, show len l = (len l - 1) + 1 by omega, pow_succ, ← mul_assoc,
    Nat.mul_mod_left] at ht
  contradiction

theorem Fits.peel (h : Fits n (p::l) a m) :
    Fits n l (a*10^span p+10*p+n.factorization p) (m*p^(n.factorization p)) := by
  obtain ⟨hg,_,_,hu⟩ := h.reg p (by simp)
  have hlo := hg.2.1
  have h₀ : a*10^span p+10*p+n.factorization p =
      OeisA67599.concatenateNats (OeisA67599.concatenateNats a p) (n.factorization p) := by
    change _ = (a*shift p+p) * shift (n.factorization p) + n.factorization p
    rw [shift_digit (by omega) hu,span,pow_succ,shift]
    ring
  constructor
  · rw [mul_assoc,h₀]
    simpa only [value, List.map_cons, List.prod_cons, fill, List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
      using h.eqn
  · rw [mul_assoc]
    exact h.digit
  · exact fun q hq => h.reg q (List.mem_cons_of_mem _ hq)

theorem Limits.square_step (h : Limits n (p::l) k s) (he : n.factorization p = 2) :
    Limits n l (k-span p) (s-span p) := by
  constructor
  · rintro ⟨q,hq,ht⟩
    have hh := h.higher ⟨q,List.mem_cons_of_mem _ hq,ht⟩
    rw [len_cons] at hh
    omega
  · intro hb
    have hh := h.squares (by
      rintro ⟨q,hq,ht⟩
      rcases List.mem_cons.mp hq with rfl|hq
      · omega
      · exact hb ⟨q,hq,ht⟩)
    rw [len_cons] at hh
    omega

theorem Limits.cube_step (h : Limits n (p::l) k s) (he : 3 ≤ n.factorization p) :
    Limits n l (k-span p) (k-span p) := by
  have hh := h.higher ⟨p,by simp,he⟩
  rw [len_cons] at hh
  constructor <;> omega

theorem not_closed (hc : Chain gs) (hs : Select gs l) (h : Fits n l a m)
    (hu : Limits n l k s) : closed (gs.headD wall) a m k s = false := by
  by_contra! hf
  have h₀ := h.band.2
  rw [places h.reg] at h₀
  have h₁ := Nat.mul_lt_mul_of_pos_right h₀ (by decide : 0 < 10000)
  have ht (p) (hp : p ∈ l) := (h.reg p hp).2.2.1
  have hb : closed (gs.headD wall) a m k s = true := by simpa using hf
  simp only [closed, Bool.and_eq_true, tall, tight, Nat.ble_eq] at hb
  apply h₁.not_ge
  by_cases hh : cube n l
  · have h₂ := extra h.reg hh (fun p hp => (hs.lower hc p hp).1)
    have h₃ := hs.budget hc ht (hu.higher hh)
    calc
      _ = (a+1)*10000*10^len l := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hb.1
      _ = m*(gs.headD wall).p*(price (gs.headD wall) k*10^len l) := mul_assoc ..
      _ ≤ _ := Nat.mul_le_mul_left _ h₃
      _ = m*((gs.headD wall).p*sq l)*10000 := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₂)
  · have h₃ := hs.budget hc ht (hu.squares hh)
    calc
      _ = (a+1)*10000*10^len l := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hb.2
      _ = m*(price (gs.headD wall) s*10^len l) := mul_assoc ..
      _ ≤ _ := Nat.mul_le_mul_left _ h₃
      _ = m*sq l*10000 := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (at_least h.reg))

def Excludes (n : ℕ) (l : List ℕ) (f : Check) : Prop :=
  ∀ ⦃a m k s⦄, Fits n l a m → Limits n l k s → (f a m k s).valid = true → False

theorem run_sound {f : Check} (hc : Chain gs) (hs : Select gs l)
    (hn : l ≠ [] → Excludes n l f) : Excludes n l (run (gs.headD wall) f) := by
  intro a m k s h hu hrun
  by_cases hl : l = []
  · subst l
    have h₁ : m = a := by simpa [value, fill] using h.eqn
    have h₂ := hu.squares (by simp [cube])
    have hz : s = 0 := Nat.eq_zero_of_le_zero h₂
    simp [run, hz, h₁, Test.valid] at hrun
  have hint := h.interval hl
  let g := gs.headD wall
  have hw : g.width ≤ len l := by
    cases l with
    | nil => contradiction
    | cons p l =>
      have h₁ := (hs.lower hc p (by simp)).2
      rw [len_cons]
      exact h₁.trans (Nat.le_add_right _ _)
  have hu' : Limits n l (hi k g.width) (hi s g.width) := by
    rw [hi_eq, hi_eq]
    exact ⟨fun hh => max_le (hu.higher hh) hw, fun hh => max_le (hu.squares hh) hw⟩
  have hn' := not_closed hc hs h hu'
  unfold run at hrun
  simp only [Bool.cond_eq_ite] at hrun
  split at hrun
  · contradiction
  rw [hn', if_neg (by decide : (false:Bool) ≠ true)] at hrun
  apply hn hl h _ hrun
  constructor
  · intro hh
    split
    · exact hu'.higher hh
    · rw [hi_eq]
      exact max_le (hu'.higher hh) (integer_le hint)
  · intro hh
    have hx := square_value h.reg hh
    rw [possible_square hint hx, if_neg (by decide : (false:Bool) ≠ true)]
    split
    · exact hu'.squares hh
    · rw [hi_eq]
      exact max_le (hu'.squares hh) (square_le hint hx)

theorem power_active {f : Check} {e i count : ℕ} (hp : 0 < p)
    (he : e < 10) (hpos : m*p^e ≤ a+e) (hi : i ≤ e) (hj : e < i+count)
    (ht : (powers f p a k count i (m*p^i)).valid = true) :
    (f (a+e) (m*p^e) k k).valid = true := by
  induction count generalizing i with
  | zero => omega
  | succ c ih =>
    change (bif Nat.ble (a+10) (m*p^i) then Test.ok
      else Test.both (f (a+i) (m*p^i) k k) (powers f p a k c (i+1) (m*p^i*p))).valid = true at ht
    have h₀ := Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp hi)
    simp only [Bool.cond_eq_ite, Nat.ble_eq, if_neg (by omega : ¬a+10 ≤ m*p^i),
      Test.valid, Bool.and_eq_true, mul_assoc, ← pow_succ] at ht
    by_cases h : i = e
    · subst i
      exact ht.1
    · exact ih (by omega) (by omega) ht.2

theorem choose_sound {g : Gate} {f : Check} (hw : g.width = span g.p)
    (hn : Excludes n l f) : Excludes n (g.p::l) (choose f g) := by
  intro a m k s h hu ht
  let b := a*10^g.width + 10*g.p
  let e := n.factorization g.p
  change (Test.both (f (b+2) (m*g.p*g.p) (k-g.width) (s-g.width))
    (powers f g.p b (k-g.width) 7 3 (m*g.p*g.p*g.p))).valid = true at ht
  rw [Test.valid, Bool.and_eq_true] at ht
  have hh := h.peel
  rw [← hw] at hh
  obtain ⟨hg,_,_,he⟩ := h.reg g.p (by simp)
  have hlo := hg.2.1
  by_cases ht' : e = 2
  · have hb := hu.square_step ht'
    rw [← hw] at hb
    change Fits n l (b+e) (m*g.p^e) at hh
    rw [ht',pow_two,← mul_assoc] at hh
    exact hn hh hb ht.1
  · have he' : 3 ≤ e := by unfold e at ht' ⊢; omega
    have hb := hu.cube_step he'
    rw [← hw] at hb
    have hm : m*g.p^e ≤ b+e := Nat.le_of_lt_succ hh.room
    have ht₀ := ht.2
    rw [show m*g.p*g.p*g.p = m*g.p^3 by ring] at ht₀
    exact hn hh hb (power_active hg.1.pos he hm he' he ht₀)

theorem walk_sound (hc : Chain gs) (hs : Select gs l) :
    l ≠ [] → Excludes n l (walk wall gs) := by
  induction hs with
  | high hl =>
    intro _ a m k s h hu ht
    have h₀ : closed wall a m k s = false := not_closed hc (.high hl) h hu
    simp [walk, h₀, Test.valid] at ht
  | @skip g gs l hs ih =>
    intro hl a m k s h hu ht
    have h₀ : closed g a m k s = false := not_closed hc hs.skip h hu
    simp only [walk, h₀, Bool.cond_false, Test.valid, Bool.and_eq_true] at ht
    exact ih ((chain_cons ..).mp hc).2 hl h hu ht.1
  | @take g gs l hs ih =>
    intro _ a m k s h hu ht
    have h₀ : closed g a m k s = false := not_closed hc hs.take h hu
    simp only [walk, h₀, Bool.cond_false, Test.valid, Bool.and_eq_true] at ht
    obtain ⟨⟨_,_,hw,_,_⟩,hc'⟩ := (chain_cons ..).mp hc
    exact choose_sound hw (run_sound hc' hs (ih hc')) h hu ht.2

theorem branch_sound (hs : Select medium l) (h : Fits n l a m)
    (ht : (branch wall medium a m).valid = true) : False :=
  run_sound verified hs (walk_sound verified hs) h
    ⟨fun _ => Nat.zero_le _,fun _ => Nat.zero_le _⟩ ht

end DecimalFixedPoint.Even
