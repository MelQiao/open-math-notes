import SharedThree

/-! # An explicit threshold for three prefixes with at most two prime factors -/

namespace DecimalFixedPoint.Shared

open OeisA67599

def PowerEnd (m q : ℕ) : Prop :=
  ∃ x e r : ℕ, x.Prime ∧ 0 < e ∧ x^e < 10^10 ∧ LastPair (x^e) r q ∧ m = x^e*r

structure Limited (m q : ℕ) : Prop where
  lower : 2 ≤ m
  before : ∀ p ∈ m.primeFactors, p < q
  fixed : a (m*q) = m*q
  shape : m < 10^14 ∨ PowerEnd m q

variable {m n b q r x e : ℕ}

private theorem long_tail (he : m=x^e*r) (hx : x^e < 10^10)
    (hm : 10^37 ≤ m) : 10^27 ≤ r := by
  by_contra! hr
  rw [he] at hm
  exact ((Nat.mul_le_mul_right r hx.le).trans_lt
    (Nat.mul_lt_mul_of_pos_left hr (by decide : 0 < 10^10))).not_ge hm

private theorem smaller (h₁ : Limited m q) (h₂ : Limited n q) (hq : q.Prime)
    (hbig : 10^91 ≤ q) (hlt : n < m) : 10^37 ≤ n := by
  have hy : 10^93 ≤ 10*shift q := by
    have hv : 10^(91+1) ∣ shift q := Nat.pow_dvd_pow _
      ((Nat.lt_digits_length_iff (b:=10) (by decide) (k:=91) q).mpr hbig)
    exact Nat.mul_le_mul_left 10 (Nat.le_of_dvd (shift_pos q) hv)
  have hc := (last_prime_iff h₁.lower hq h₁.before).mp h₁.fixed
  have hd := (last_prime_iff h₂.lower hq h₂.before).mp h₂.fixed
  have ha := (prefix_range hq hc).1
  have hb := (prefix_range hq hd).1
  rw [mul_assoc 10,mul_left_comm 10] at hc hd
  obtain ⟨L,hL,h, _⟩ := offset hc hd (by omega)
  have hm : 10^14 ≤ m := by
    have := Nat.le_mul_of_pos_left (10*shift q) hL
    omega
  obtain ⟨p,u,w,_,_,hu,hp,h₃⟩ := h₁.shape.resolve_left (by omega)
  have hg := direct hp.lower h₂.lower hp.prime hq hp.before hp.last h₂.before
    (hlt.trans_eq h₃) hp.fixed h₂.fixed
  have hb' : 10*(1+a n*(n-10)) ≤ n*n := by
    linarith only [hb,Nat.mul_le_mul_right n hb.le,
      Nat.mul_le_mul_left (a n) (Nat.sub_le n 10)]
  by_contra! hn
  have he : 10*(10*shift q) < 10^94 :=
    calc
      _ < 10*((p^u)^2*(1+a n*(n-10))) := Nat.mul_lt_mul_of_pos_left hg (by decide)
      _ = (p^u)^2*(10*(1+a n*(n-10))) := by ring
      _ ≤ (10^10)^2*(10^37*10^37) := Nat.mul_le_mul (Nat.pow_le_pow_left hu.le _)
        (hb'.trans (Nat.mul_le_mul hn.le hn.le))
      _ = _ := by decide
  omega

theorem no_three (h₁ : Limited m q) (h₂ : Limited n q) (h₃ : Limited b q)
    (hq : q.Prime) (hbig : 10^91 ≤ q) (hm : n < m) (hn : b < n) : False := by
  have hb := smaller h₁ h₃ hq hbig (hn.trans hm)
  obtain ⟨x,e,r,hx,he,hM,h₄,hr⟩ := h₁.shape.resolve_left (by omega)
  obtain ⟨y,f,s,hy,hf,hN,h₅,hs⟩ := h₂.shape.resolve_left (by omega)
  obtain ⟨z,g,v,hz,hg,hP,h₆,hv⟩ := h₃.shape.resolve_left (by omega)
  have hr' := long_tail hr hM (by omega)
  have hs' := long_tail hs hN (by omega)
  have hv' := long_tail hv hP hb
  rw [hr,hs] at hm
  rw [hs,hv] at hn
  exact no_three_powers h₄ h₅ h₆ hq hx hy hz he hf hg hm hn hM hN hP
    hr' hs' hv' (by decide) (by decide) (by omega)

end DecimalFixedPoint.Shared
