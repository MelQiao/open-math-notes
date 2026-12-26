import TileSeries
import TilePair

/-! # Reading factors of a word of length three -/

namespace DecimalFixedPoint.Triples
open OeisA67599 Tiles

variable {n W b z p c x r : ℕ}

structure Pattern (n W b : ℕ) : Prop where
  hn : 2 ≤ n
  ha : a n=n
  hw : 100≤W
  hw' : W<1000
  hb : 2≤b
  he : n=W*series 3 b
  hu : Entry n 1

def left (W : ℕ) := W%100*10+W/100

def right (W : ℕ) := W%10*100+W/10

def fits (W z : ℕ) : Bool :=
  let t := shift z
  let v := 999*z
  (v+W)%t==0 || (v+left W)%t==0 || (v+right W)%t==0

theorem turns (hw : 100≤W) (hw' : W<1000) (hc : 0<c) (hc' : c≤999)
    (ht : c*10^x ≡ W [MOD 999]) : c=W ∨ c=left W ∨ c=right W := by
  have hh : 10^x ≡ 10^(x%3) [MOD 999] := by
    have h := (show 10^3 ≡ 1 [MOD 999] by decide).pow (x/3)
    rw [one_pow,← pow_mul] at h
    simpa only [← pow_add,Nat.mod_add_div, mul_one] using h.mul_left (10^(x%3))
  have he := (hh.mul_left c).symm.trans ht
  have h₀ := Nat.mod_lt x (by decide : 0<3)
  unfold left right
  rcases show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega with h|h|h
  · left
    rw [h,pow_zero,mul_one] at he
    unfold Nat.ModEq at he
    omega
  · right; right
    rw [h,pow_one] at he
    have h₁ := he.mul_right 100
    rw [mul_assoc,show 10*100=999+1 by decide,mul_add,mul_one] at h₁
    have h₂ : c ≡ W*100 [MOD 999] := Nat.mul_modulus_add_modEq_iff.mp h₁
    unfold Nat.ModEq at h₂
    omega
  right;left
  rw [h,show 10^2=100 by decide] at he
  have h₁ := he.mul_right 10
  rw [mul_assoc,show 100*10=999+1 by decide,mul_add,mul_one] at h₁
  have h₂ : c ≡ W*10 [MOD 999] := Nat.mul_modulus_add_modEq_iff.mp h₁
  unfold Nat.ModEq at h₂
  omega

theorem Pattern.size (h : Pattern n W b) :
    n<10^(3*b) ∧ 10^(3*b) ∣ 999*n+W := by
  rw [h.he]
  refine ⟨repeated_lt (by exact h.hw') b,⟨W,?_⟩⟩
  have he := series_eq 3 b
  rw [show 10^3-1=999 by decide] at he
  rw [← he]
  ring

theorem Pattern.read (h : Pattern n W b) (hz : 0<z) (hm : Entry n z) : fits W z := by
  obtain ⟨c,x,hc,hc',ht,hd⟩ := read_entry h.hn h.ha hz hm h.size.1
    (by have := h.hw;omega) (by have := h.hw';omega) h.size.2
  unfold fits
  simp only [Bool.or_eq_true,beq_iff_eq,← Nat.dvd_iff_mod_eq_zero]
  rcases turns h.hw h.hw' hc hc' ht with rfl|he|he
  · exact .inl (.inl hd)
  · exact .inl (.inr (he ▸ hd))
  exact .inr (he ▸ hd)

theorem Pattern.factor (h : Pattern n W b) (hp : p.Prime) (hd : p ∣ n) : fits W p :=
  h.read hp.pos (prime_entry (Nat.mem_primeFactors.mpr ⟨hp,hd,by have := h.hn;omega⟩))

theorem Pattern.unit (h : Pattern n W b) : fits W 1 := by
  exact h.read (by decide) h.hu

theorem Pattern.sub (h : Pattern n W b) (hr : r ∣ b) (hp : p.Prime)
    (hd : p ∣ series 3 r) : fits W p :=
  h.factor hp (hd.trans ((subseries (by decide) hr).trans
    (by rw [h.he]; exact dvd_mul_left _ _)))

end DecimalFixedPoint.Triples
