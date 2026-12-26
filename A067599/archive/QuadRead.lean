import TilePair

/-! # Prime factors as cyclic substrings of a four-digit word -/

namespace DecimalFixedPoint.Quads
open OeisA67599 Tiles

variable {n W b p c x r : ℕ}

structure Pattern (n W b : ℕ) : Prop where
  hn : 2 ≤ n
  ha : a n=n
  hw : 1000≤W
  hw' : W<10000
  hb : 4≤b
  he : n=W*series 4 b

def left (W : ℕ) := W%1000*10+W/1000
def half (W : ℕ) := W%100*100+W/100
def right (W : ℕ) := W%10*1000+W/10

def anyTurn (P : ℕ → Bool) (W : ℕ) : Bool :=
  P W || P (left W) || P (half W) || P (right W)

def fits (W p : ℕ) : Bool :=
  anyTurn (fun t => (9999*p+t)%(shift p)==0) W

theorem turns (hw : 1000≤W) (hw' : W<10000) (hc : 0<c) (hc' : c≤9999)
    (ht : c*10^x ≡ W [MOD 9999]) : c=W ∨ c=left W ∨ c=half W ∨ c=right W := by
  have hh : 10^x ≡ 10^(x%4) [MOD 9999] := by
    have h := (show 10^4 ≡ 1 [MOD 9999] by decide).pow (x/4)
    rw [one_pow,← pow_mul] at h
    simpa only [← pow_add,Nat.mod_add_div, mul_one] using h.mul_left (10^(x%4))
  have he := (hh.mul_left c).symm.trans ht
  have h₀ := Nat.mod_lt x (by decide : 0<4)
  unfold left half right
  rcases show x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 by omega with h|h|h|h
  · left
    rw [h,pow_zero,mul_one] at he
    unfold Nat.ModEq at he
    omega
  · right;right;right
    rw [h,pow_one] at he
    have h₁ := he.mul_right 1000
    rw [mul_assoc,show 10*1000=9999+1 by decide,mul_add,mul_one] at h₁
    have h₂ : c ≡ W*1000 [MOD 9999] := Nat.mul_modulus_add_modEq_iff.mp h₁
    unfold Nat.ModEq at h₂
    omega
  · right;right;left
    rw [h,show 10^2=100 by decide] at he
    have h₁ := he.mul_right 100
    rw [mul_assoc,show 100*100=9999+1 by decide,mul_add,mul_one] at h₁
    have h₂ : c ≡ W*100 [MOD 9999] := Nat.mul_modulus_add_modEq_iff.mp h₁
    unfold Nat.ModEq at h₂
    omega
  right;left
  rw [h,show 10^3=1000 by decide] at he
  have h₁ := he.mul_right 10
  rw [mul_assoc,show 1000*10=9999+1 by decide,mul_add,mul_one] at h₁
  have h₂ : c ≡ W*10 [MOD 9999] := Nat.mul_modulus_add_modEq_iff.mp h₁
  unfold Nat.ModEq at h₂
  omega

theorem Pattern.size (h : Pattern n W b) :
    n<10^(4*b) ∧ 10^(4*b) ∣ 9999*n+W := by
  rw [h.he]
  refine ⟨repeated_lt (by exact h.hw') b,⟨W,?_⟩⟩
  have he := series_eq 4 b
  rw [show 10^4-1=9999 by decide] at he
  rw [← he]
  ring

theorem Pattern.factor (h : Pattern n W b) (hp : p.Prime) (hd : p ∣ n) : fits W p := by
  have hm := prime_entry (Nat.mem_primeFactors.mpr ⟨hp,hd,by have := h.hn;omega⟩)
  obtain ⟨c,x,hc,hc',ht,hs⟩ := read_entry h.hn h.ha hp.pos hm h.size.1
    (by have := h.hw;omega) (by have := h.hw';omega) h.size.2
  simp only [fits,anyTurn,Bool.or_eq_true,beq_iff_eq,← Nat.dvd_iff_mod_eq_zero]
  rcases turns h.hw h.hw' hc hc' ht with rfl|he|he|he
  · exact .inl (.inl (.inl hs))
  · exact .inl (.inl (.inr (he ▸ hs)))
  · exact .inl (.inr (he ▸ hs))
  exact .inr (he ▸ hs)

theorem Pattern.sub (h : Pattern n W b) (hr : r ∣ b) (hp : p.Prime)
    (hd : p ∣ series 4 r) : fits W p :=
  h.factor hp (hd.trans ((subseries (by decide) hr).trans
    (by rw [h.he]; exact dvd_mul_left _ _)))

end DecimalFixedPoint.Quads
