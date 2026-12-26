import CycleCases
import CycleSymbol

/-! # No three-digit word can give the geometric sum the required residue modulo 80 -/

namespace DecimalFixedPoint.Triples
open OeisA67599 Tiles

variable {n W b p : ℕ}

private def residues (W y : ℕ) : Prop :=
  if W=191 then y=1 ∨ y=9 ∨ y=71 ∨ y=79 else y=1 ∨ y=31

private theorem digits (hs : fits W p) (M : ℕ) (hm : M ∣ shift p) :
    M ∣ 999*p+W ∨ M ∣ 999*p+left W ∨ M ∣ 999*p+right W := by
  simp only [fits,Bool.or_eq_true,beq_iff_eq,← Nat.dvd_iff_mod_eq_zero] at hs
  rcases hs with (hs|hs)|hs
  · exact .inl (hm.trans hs)
  · exact .inr (.inl (hm.trans hs))
  exact .inr (.inr (hm.trans hs))

private theorem suffix {c : ℕ} (hd : 1000 ∣ 999*p+c) : p%1000=c%1000 := by
  have hh := (Nat.modEq_zero_iff_dvd.mpr hd).add_right p
  rw [show 999*p+c+p=1000*p+c by ring,zero_add] at hh
  exact (Nat.modulus_mul_add_modEq_iff.mp hh).symm

private theorem residue {c : ℕ} (hd : 80 ∣ 999*p+c) : p%80=41*c%80 := by
  have hh := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd 41)).add_right p
  rw [show 41*(999*p+c)+p=80*(512*p)+41*c by ring,zero_add] at hh
  exact (Nat.modulus_mul_add_modEq_iff.mp hh).symm

private theorem fourth (h : Pattern n W b) (hp : p.Prime)
    (hd : p ∣ series 3 b) : residues W (p%80) := by
  have hs := h.factor hp (hd.trans (by rw [h.he];exact dvd_mul_left _ _))
  have hi : 1000≤p := by
    by_contra! hl
    obtain ⟨h₁,h₂,h₃⟩ := h.exclude hp hd hl
    have hh := (Nat.lt_digits_length_iff (b:=10) (k:=2) (by decide) p).mpr h₁
    have ht : 1000 ∣ shift p := pow_dvd_pow 10 hh
    have hn : p≠119 := by rintro rfl;exact (by decide +kernel : ¬Nat.Prime 119) hp
    have hu := (digits hs 1000 ht).imp suffix (fun h => h.imp suffix suffix)
    rw [Nat.mod_eq_of_lt hl] at hu
    rcases h.options with rfl|rfl|rfl <;> norm_num [left,right] at hu <;> omega
  have hx := (Nat.lt_digits_length_iff (b:=10) (k:=3) (by decide) p).mpr hi
  have ht : 80 ∣ shift p := dvd_trans (by decide : 80 ∣ 10^4) (pow_dvd_pow 10 hx)
  obtain ⟨h₁,h₂⟩ := h.mod80 hp hd hi
  have hu := (digits hs 80 ht).imp residue (fun h => h.imp residue residue)
  rcases h.options with rfl|rfl|rfl <;>
    norm_num [left,right] at hu <;> norm_num [residues] <;> omega

private theorem closed (x y : ℕ) (hx : residues W x) (hy : residues W y) :
    residues W ((x*y)%80) := by
  unfold residues at *
  by_cases hw : W=191 <;> simp only [hw,if_pos,if_false] at hx hy ⊢
  · rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;> decide
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> decide

private theorem all_factors (h : Pattern n W b) (u : ℕ) (hu : u ∣ series 3 b) :
    residues W (u%80) := by
  have hb : 0<series 3 b := by
    have he := h.he
    have hn := h.hn
    by_contra! h₀
    rw [Nat.eq_zero_of_le_zero h₀,mul_zero] at he
    omega
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases he : u=1
    · subst u
      unfold residues
      split <;> decide
    obtain ⟨p,hp,hpu⟩ := Nat.exists_prime_and_dvd he
    have hv := ih (u/p) (Nat.div_lt_self (Nat.pos_of_dvd_of_pos hu hb) hp.one_lt)
      ((Nat.div_dvd_of_dvd hpu).trans hu)
    have hx := closed _ _ hv (fourth h hp (hpu.trans hu))
    rw [← Nat.mul_mod,Nat.div_mul_cancel hpu] at hx
    exact hx

theorem impossible (h : Pattern n W b) : False := by
  have hx := all_factors h _ (dvd_refl _)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le h.hb
  have hv : series 3 b%80=41 := by
    rw [hj,add_comm,show j+2=j+1+1 by omega,series,series]
    norm_num
    omega
  rw [hv,residues] at hx
  split at hx <;> omega

end DecimalFixedPoint.Triples
