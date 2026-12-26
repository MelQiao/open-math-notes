import SmoothData

/-! # Products of lower bounds, and the exponent loops -/

namespace DecimalFixedPoint.Smooth

open Tri

variable {gs : List Entry} {g : Entry} {x y : Data} {a b p e : ℕ}

private theorem pow_lower (hp : 2 ≤ p) (he : 1 ≤ e) :
    p * shift e ≤ p^e * 10 := by
  have hv : p*e ≤ p^e := by
    induction e, he using Nat.le_induction with
    | base => simp
    | succ e he ih =>
      rw [pow_succ,mul_add,mul_one]
      have := Nat.mul_le_mul_left (p^e) hp
      have := (Nat.mul_le_mul_left p he).trans ih
      omega
  calc
    _ ≤ p*(10*e) := Nat.mul_le_mul_left _ (shift_le he)
    _ = p*e*10 := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ hv

theorem Chain.price (h : Chain gs x) (hg : Proper gs) :
    low gs*x.s ≤ x.v*high gs := by
  induction h with
  | nil => exact le_rfl
  | @skip g gs y _ ih =>
    have hp := proper_head hg
    have ht := lt_shift g.p
    rw [← widthOf_eq hp.1.pos hp.2] at ht
    have hw : g.p ≤ 1*(10*widthOf g.p) := by omega
    have h := Nat.mul_le_mul hw (ih (proper_rest hg))
    rw [one_mul] at h
    simp only [low,high,List.map_cons,List.prod_cons] at h ⊢
    convert h using 1 <;> ac_rfl
  | @take g gs y e he hh _ ih =>
    obtain ⟨hp,hu⟩ := proper_head hg
    have hf : g.p*(widthOf g.p*radix e) ≤ (g.p^e)*(10*widthOf g.p) := by
      rw [radix_eq he hh]
      convert Nat.mul_le_mul_right (widthOf g.p) (pow_lower hp.two_le he) using 1 <;> ac_rfl
    have h := Nat.mul_le_mul hf (ih (proper_rest hg))
    simp only [low,high,join,stamp,List.map_cons,List.prod_cons,Nat.mul_eq,rawPow] at h ⊢
    convert h using 1 <;> ac_rfl

theorem high_pos (gs : List Entry) : 0 < high gs := by
  induction gs with
  | nil => exact Nat.one_pos
  | cons g gs ih =>
    have hp : 0 < 10 * widthOf g.p := by
      simp only [widthOf,Bool.cond_eq_ite]
      split <;> decide
    exact Nat.mul_pos hp ih

def fits (a b : ℕ) (gs : List Entry) (x : Data) : Prop :=
  x.v*a*low gs < x.s*b*high gs

theorem fits_of (hg : Proper gs) (hy : Chain gs y)
    (h : (join x y).v*a < (join x y).s*b) : fits a b gs x := by
  have hc := (hy.positive hg).2.1
  have hs : 0 < y.s := by omega
  have ht := Nat.mul_le_mul_left (x.v*a) (hy.price hg)
  have hz := Nat.mul_lt_mul_of_pos_right h (high_pos gs)
  simp only [join,Nat.mul_eq] at hz
  unfold fits
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le y.s)
  calc
    _ = x.v*a*(low gs*y.s) := by ac_rfl
    _ ≤ _ := ht
    _ = x.v*y.v*a*high gs := by ac_rfl
    _ < _ := hz
    _ = _ := by ac_rfl

private theorem batch_step (next : Visit) (p c s l h k e u : ℕ) :
    batch next p c s l h (k+1) e u =
      bif Nat.ble h (u*l) then .single true 1
      else .pair (next ⟨u,c+e,s⟩) (batch next p c s l h k (e+1) (u*p)) := rfl

private theorem picked {next : Visit} {c s l h k r m : ℕ} (hp : 0 < p)
    (h₁ : r ≤ e) (h₂ : e < r+k) (hf : m*p^e*l < h)
    (ht : (batch next p c s l h k r (m*p^r)).accept = true) :
    (next ⟨m*p^e,c+e,s⟩).accept = true := by
  induction k generalizing r with
  | zero => omega
  | succ k ih =>
    have h₃ := (Nat.mul_le_mul_right l (Nat.mul_le_mul_left m
      (Nat.pow_le_pow_right hp h₁))).trans_lt hf
    rw [batch_step] at ht
    simp only [Bool.cond_eq_ite,Nat.ble_eq,if_neg h₃.not_ge,Jobs.accept,
      Bool.and_eq_true] at ht
    rcases h₁.eq_or_lt with h|h
    · exact h ▸ ht.1
    · apply ih (r := r+1) h (by omega)
      rw [pow_succ,← mul_assoc]
      exact ht.2

theorem skipped {next : Visit} (ht : (choices next a b g gs x).accept = true) :
    (next x).accept = true := by
  rw [choices,Jobs.accept,Bool.and_eq_true] at ht
  exact ht.1

theorem selected {next : Visit} (hp : 0 < g.p) (he : 1 ≤ e) (hh : e ≤ 131)
    (hf : fits a b gs (join x (stamp g.p e)))
    (ht : (choices next a b g gs x).accept = true) :
    (next (join x (stamp g.p e))).accept = true := by
  simp only [choices,Jobs.accept,Bool.and_eq_true,Nat.mul_eq,rawPow] at ht
  have h : x.v * g.p^e * (a * low gs) <
      b * high gs * (x.s * widthOf g.p) * radix e := by
    simp only [fits,join,stamp,Nat.mul_eq,rawPow] at hf
    convert hf using 1 <;> ac_rfl
  simp only [join,stamp,Nat.mul_eq,Nat.add_eq,rawPow]
  have hc : x.c * (widthOf g.p*radix e)+(g.p*radix e+e) =
      (x.c*widthOf g.p+g.p)*radix e+e := by ring
  rw [hc,← mul_assoc x.s]
  simp only [radix,Bool.cond_eq_ite,Nat.ble_eq] at h ⊢
  split at h <;> rename_i ha
  · rw [if_pos ha]
    have ht' := ht.2.1
    rw [show x.v*g.p=x.v*g.p^1 by rw [pow_one]] at ht'
    exact picked hp he (by omega) h ht'
  · rw [if_neg ha]
    split at h <;> rename_i hb
    · rw [if_pos hb]
      exact picked hp (by omega) (by omega) h ht.2.2.1
    · rw [if_neg hb]
      exact picked hp (by omega) (by omega) h ht.2.2.2

end DecimalFixedPoint.Smooth
