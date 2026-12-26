import TilePair

/-! # Residues of the prime divisors of 1 + 100 + ... + 100^(b-1) -/

namespace DecimalFixedPoint.Tiles

variable {x p b : ℕ}

theorem three_digits (hx : Valid x) (hc : Nat.Coprime b 30) (hp : p.Prime)
    (hd : p ∣ series 2 b) (he : Compatible x p) : 100 ≤ p := by
  have h := Nat.Coprime.of_dvd_left hd (sieve hc)
  have hh : ¬p ∣ smallProduct := hp.coprime_iff_not_dvd.mp h
  have h₃ : ¬3 ∣ p := fun e => (show Nat.Prime 3 by decide).ne_one
    ((Nat.Coprime.of_dvd_left e h).eq_one_of_dvd (by decide))
  have h₇ : ¬7 ∣ p := fun e => (show Nat.Prime 7 by decide).ne_one
    ((Nat.Coprime.of_dvd_left e h).eq_one_of_dvd (by decide))
  have ho := hp.eq_two_or_odd
  have hl := hp.two_le
  unfold Compatible at he
  unfold Valid at hx
  by_contra! hu
  rcases lt_or_ge p 10 with hl'|hl'
  · rw [shift_digit hp.pos hl'] at he
    omega
  have hs : shift p=100 := by
    have h₁ := (Nat.lt_digits_length_iff (b:=10) (k:=1) (by decide) p).mpr hl'
    have h₂ := (Nat.digits_length_le_iff (b:=10) (k:=2) (by decide) p).mpr hu
    rw [shift,show (Nat.digits 10 p).length=2 by omega]
    rfl
  rw [hs] at he
  have hv : p=13 ∨ p=17 ∨ p=19 ∨ p=31 ∨ p=41 ∨ p=61 ∨ p=71 := by omega
  apply hh
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem ends (hx : Valid x) (hc : Nat.Coprime b 30) (hp : p.Prime)
    (hd : p ∣ series 2 b) (he : Compatible x p) :
    p%40=(101+10*x)%40 ∨ (x%2=1 ∧ p%40=(101*x+10)%40) := by
  have hl := three_digits hx hc hp hd he
  have h₁ := (Nat.lt_digits_length_iff (b:=10) (k:=2) (by decide) p).mpr hl
  have h₂ : 1000 ∣ shift p := pow_dvd_pow 10 h₁
  have ho := hp.eq_two_or_odd
  unfold Valid at hx
  rcases he with h|h
  · have := h₂.trans h
    omega
  · have := h₂.trans h
    omega

/-- For 3 and 9 use the residues of the full geometric sum.
For 4, 6 and 7 use the repunit divisor. -/
def keep (x r : ℕ) : Bool :=
  if x=3 then r%8==1 || r%8==3
  else if x=9 then r%8==1 || r%8==7
  else if x=7 then r==1 || r==7 || r==9 || r==11 || r==13 || r==19 || r==23 || r==37
  else if x=4 ∨ x=6 then r%20==1
  else true

private theorem closed : ∀ z : Fin 10, ∀ y : Fin 40, keep z y →
    keep z ((y.val*((101+10*z.val)%40))%40) ∧
    (z.val%2=1 → keep z ((y.val*((101*z.val+10)%40))%40)) := by decide +kernel

theorem product (hx : Valid x) (hc : Nat.Coprime b 30)
    (h : ∀ p : ℕ, p.Prime → p ∣ series 2 b → Compatible x p)
    (u : ℕ) (hu : u ∣ series 2 b) : keep x (u%40) := by
  have hb : 0 < series 2 b := by
    by_cases he : b=0
    · rw [he] at hc
      exact absurd hc (by decide)
    cases b with
    | zero => contradiction
    | succ b => rw [series]; omega
  have h₀ : x < 10 := by unfold Valid at hx; omega
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases he : u=1
    · subst u
      simp [keep]
    obtain ⟨p,hp,hpu⟩ := Nat.exists_prime_and_dvd he
    have hv := ih (u/p) (Nat.div_lt_self (Nat.pos_of_dvd_of_pos hu hb) hp.one_lt)
      ((Nat.div_dvd_of_dvd hpu).trans hu)
    have ht := closed ⟨x,h₀⟩ ⟨u/p%40,Nat.mod_lt _ (by decide)⟩ hv
    change keep x ((u/p%40*((101+10*x)%40))%40) ∧
      (x%2=1 → keep x ((u/p%40*((101*x+10)%40))%40)) at ht
    have h₁ := ends hx hc hp (hpu.trans hu) (h p hp (hpu.trans hu))
    have hu' : u%40=(u/p%40*(p%40))%40 := by
      rw [← Nat.mul_mod,Nat.div_mul_cancel hpu]
    rw [hu']
    rcases h₁ with e|⟨e,e'⟩
    · rw [e]; exact ht.1
    rw [e']; exact ht.2 e

theorem impossible (hx : Valid x) (hb : 2 ≤ b)
    (h : ∀ p : ℕ, p.Prime → p ∣ series 2 b → Compatible x p) : False := by
  have hc := period_test hx h
  have h₂ := Nat.Coprime.of_dvd_right (by decide : 2 ∣ 30) hc
  have h₃ : 3 ≤ b := by
    by_contra! h'
    rw [show b=2 by omega] at h₂
    exact absurd h₂ (by decide)
  have hs := product hx hc h _ (dvd_refl (series 2 b))
  have ht := product hx hc h _ (odd_part h₂)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le h₃
  rw [hj,show 3+j=j+1+1+1 by omega] at hs ht
  have hr : series 1 (j+1+1+1)%40=31 := by
    rw [series,series,series]
    norm_num
    omega
  have hr' : series 2 (j+1+1+1)%40=21 := by
    rw [series,series]
    norm_num
    omega
  rw [hr] at ht
  rw [hr'] at hs
  rcases hx with rfl|rfl|rfl|rfl|rfl <;>
    first | exact absurd ht (by decide) | exact absurd hs (by decide)

end DecimalFixedPoint.Tiles
