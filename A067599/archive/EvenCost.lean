import EvenData
import Odd

/-!
# Lower bounds for the cost of every remaining suffix

We charge p² / 10^(digits p + 1) for a prime p at least 37.
The lookup table uses scale 10000, with one 34-bit cell per length.
Its generation is immaterial: all the inequalities used below are proved
directly in Lean. The final row is justified for every prime from 317 on.
-/

namespace DecimalFixedPoint.Even

open DecimalFixedPoint.Odd

def span (p : ℕ) := (Nat.digits 10 p).length + 1
def len (l : List ℕ) := (l.map span).sum

def StepOK (g r : Gate) : Prop :=
  37 ≤ g.p ∧ g.p ≤ r.p ∧ g.width = span g.p ∧ g.width ≤ r.width ∧
    ∀ i : Fin 81, price g i ≤ price r i ∧
      price g i * 10^g.width ≤ price r (i.val - g.width) * g.p^2

def Chain (gs : List Gate) : Prop :=
  ∀ x ∈ gs.zip (gs.tail ++ [wall]), StepOK x.1 x.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem verified : Chain medium := by
  unfold Chain StepOK
  decide +kernel

theorem wall_bound : ∀ i : Fin 81, price wall i ≤ 10000*10^((i.val+4)/5) := by
  decide +kernel

theorem chain_cons (g : Gate) (gs : List Gate) :
    Chain (g::gs) ↔ StepOK g (gs.headD wall) ∧ Chain gs := by
  cases gs <;> simp [Chain]

/-- List of permissible prime blocks, with an unrestricted tail from 317 on. -/
inductive Select : List Gate → List ℕ → Prop
  | high {l} (hl : ∀ p ∈ l, 317 ≤ p) : Select [] l
  | skip {g gs l} (h : Select gs l) : Select (g::gs) l
  | take {g gs l} (h : Select gs l) : Select (g::gs) (g.p::l)

variable {g : Gate} {gs : List Gate} {l : List ℕ} {k p : ℕ}

theorem Select.lower (h : Select gs l) (hc : Chain gs) :
    ∀ p ∈ l, (gs.headD wall).p ≤ p ∧ (gs.headD wall).width ≤ span p := by
  induction h with
  | high hl =>
    intro p hp
    have h := hl p hp
    have he := (Nat.lt_digits_length_iff (b := 10) (k := 2) (by decide) p).mpr
      (by norm_num; omega)
    change 317 ≤ p ∧ 4 ≤ (Nat.digits 10 p).length+1
    omega
  | @skip g gs l _ ih =>
    intro p hp
    obtain ⟨⟨_,hp',_,hw,_⟩,hc'⟩ := (chain_cons ..).mp hc
    have hh := ih hc' p hp
    exact ⟨hp'.trans hh.1,hw.trans hh.2⟩
  | @take g gs l _ ih =>
    intro p hp
    obtain ⟨⟨_,hp',hgw,hw,_⟩,hc'⟩ := (chain_cons ..).mp hc
    rcases List.mem_cons.mp hp with rfl|hp
    · exact ⟨le_rfl,hgw.le⟩
    · have hh := ih hc' p hp
      exact ⟨hp'.trans hh.1,hw.trans hh.2⟩

theorem len_cons (p : ℕ) (l : List ℕ) : len (p::l) = span p + len l := by
  simp [len]

theorem large_price (hp : 317 ≤ p) (ht : p < 250000000) :
    10^(span p + (span p+4)/5) ≤ p^2 := by
  let d := (Nat.digits 10 p).length
  have hd : 2 < d := (Nat.lt_digits_length_iff (b := 10) (k := 2) (by decide) p).mpr
    (by norm_num; omega)
  have hu : d ≤ 9 := (Nat.digits_length_le_iff (b := 10) (k := 9) (by decide) p).mpr
    (by norm_num; omega)
  have hm : 10^(d-1) ≤ p := (Nat.lt_digits_length_iff (b := 10) (k := d-1)
    (by decide) p).mp (by change d-1 < d; omega)
  change 10^(d+1 + (d+1+4)/5) ≤ p^2
  interval_cases d <;> norm_num at hm ⊢ <;> nlinarith

theorem large_list (hl : ∀ p ∈ l, 317 ≤ p) (ht : ∀ p ∈ l, p < 250000000) :
    10^((len l+4)/5 + len l) ≤ sq l := by
  induction l with
  | nil => decide
  | cons p l ih =>
    have hp := large_price (hl p (by simp)) (ht p (by simp))
    have hh := ih (fun q h => hl q (by simp [h])) (fun q h => ht q (by simp [h]))
    apply le_trans _ (Nat.mul_le_mul hp hh)
    rw [← pow_add, len_cons]
    apply Nat.pow_le_pow_right (by decide)
    omega

theorem hi_eq (a b : ℕ) : hi a b = max a b := by
  simp only [hi, Bool.cond_eq_ite, Nat.ble_eq]
  split <;> omega

theorem lo_eq (a b : ℕ) : lo a b = min a b := by
  simp only [lo, Bool.cond_eq_ite, Nat.ble_eq]
  split <;> omega

theorem price_cap (g : Gate) (k : ℕ) : price g k = price g (min 80 k) := by
  simp [price, cost, lo_eq]

theorem Select.budget (h : Select gs l) (hc : Chain gs) (ht : ∀ p ∈ l, p < 250000000)
    (hk : k ≤ len l) : price (gs.headD wall) k * 10^(len l) ≤ 10000 * sq l := by
  induction h generalizing k with
  | @high l hl =>
    change price wall k * 10^len l ≤ _
    rw [price_cap wall k]
    have hw := wall_bound ⟨min 80 k, by omega⟩
    change price wall (min 80 k) ≤ 10000*10^((min 80 k+4)/5) at hw
    apply le_trans (Nat.mul_le_mul_right _ hw)
    rw [mul_assoc, ← pow_add]
    apply Nat.mul_le_mul_left
    apply le_trans _ (large_list hl ht)
    apply Nat.pow_le_pow_right (by decide)
    omega
  | @skip g gs l _ ih =>
    obtain ⟨⟨_,_,_,_,hp⟩,hc'⟩ := (chain_cons ..).mp hc
    have hv := (hp ⟨min 80 k, by omega⟩).1
    have h₀ : price g k ≤ price (gs.headD wall) k := by
      rw [price_cap g k, price_cap (gs.headD wall) k]
      exact hv
    exact le_trans (Nat.mul_le_mul_right _ h₀) (ih hc' ht hk)
  | @take g gs l _ ih =>
    obtain ⟨⟨_,_,hw,_,hp⟩,hc'⟩ := (chain_cons ..).mp hc
    rw [len_cons, ← hw] at hk
    have hv := (hp ⟨min 80 k,by omega⟩).2
    have h₀ : price g k * 10^g.width ≤ price (gs.headD wall) (min 80 k - g.width) * g.p^2 := by
      rw [price_cap g k]
      exact hv
    have h₁ := ih hc' (fun p h => ht p (List.mem_cons_of_mem _ h))
      (show min 80 k - g.width ≤ len l by omega)
    rw [len_cons, ← hw, pow_add, ← mul_assoc]
    apply le_trans (Nat.mul_le_mul_right _ h₀)
    rw [mul_right_comm]
    apply le_trans (Nat.mul_le_mul_right _ h₁)
    change _ ≤ 10000*(g.p^2*sq l)
    exact le_of_eq (by ac_rfl)

theorem Select.start (hs : List.Sublist l (gs.map Gate.p)) {r : List ℕ}
    (hr : ∀ p ∈ r, 317 ≤ p) : Select gs (l ++ r) := by
  induction gs generalizing l with
  | nil =>
    have : l = [] := by simpa using hs
    simpa [this] using Select.high hr
  | cons g gs ih =>
    rw [List.map_cons] at hs
    cases hs with
    | cons => exact .skip (ih (by assumption))
    | cons_cons => exact .take (ih (by assumption))

end DecimalFixedPoint.Even
