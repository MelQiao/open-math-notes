import Moduli
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.Choose

/-! # Avoid all congruences through each of several specified indices -/

namespace DecimalFixedPoint.Span

open Finset

variable {p i j a b K : ℕ} {S : Finset ℕ}

private theorem digit (hp : p.Prime) (ha : 1 ≤ a) (ha' : a < p) (hb : b < p)
    (hx : p^i*a ≡ p^j*b [MOD p^(i+1)]) : j ≤ i ∧ (i = j → a = b) := by
  constructor
  · by_contra! hh
    have hd := dvd_mul_of_dvd_left (Nat.pow_dvd_pow p (show i+1 ≤ j from hh)) b
    have h := Nat.modEq_zero_iff_dvd.mp (hx.trans (Nat.modEq_zero_iff_dvd.mpr hd))
    rw [pow_succ] at h
    exact ha'.not_ge (Nat.le_of_dvd ha (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) h))
  · rintro rfl
    have ha₀ := Nat.mul_lt_mul_of_pos_left ha' (pow_pos hp.pos i)
    have hb₀ := Nat.mul_lt_mul_of_pos_left hb (pow_pos hp.pos i)
    rw [pow_succ] at hx
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (hx.eq_of_lt_of_lt ha₀ hb₀)

/-- The first digit which differs from the reference gives a disjoint
collection of (e+1)(p-1) choices. Each old index blocks just one. -/
theorem choose_digit (hp : p.Prime) (t e : ℕ) (h : S.card < (e+1)*(p-1)) :
    ∃ i ≤ e, ∃ r : ℕ, p^i ∣ r ∧ ∀ z ∈ S, ¬ (t+r ≡ z [MOD p^(i+1)]) := by
  by_contra! hn
  let T := Fin (e+1) × Fin (p-1)
  have hit (x : T) : ∃ z : ↥S, t+p^x.1.val*(x.2.val+1) ≡ z.val [MOD p^(x.1.val+1)] := by
    obtain ⟨z,hz,hz'⟩ := hn x.1.val (Nat.le_of_lt_succ x.1.isLt) _ (dvd_mul_right _ (x.2.val+1))
    exact ⟨⟨z,hz⟩,hz'⟩
  choose f hf using hit
  have le (x y : T) (hxy : f x = f y) (hl : x.1.val ≤ y.1.val) :
      y.1.val ≤ x.1.val ∧ (x.1.val = y.1.val → x.2.val+1 = y.2.val+1) := by
    have hu := hf y
    rw [← hxy] at hu
    exact digit hp (Nat.succ_pos _) (by have := x.2.isLt;omega) (by have := y.2.isLt;omega)
      (Nat.ModEq.add_left_cancel' t ((hf x).trans
        (hu.symm.of_dvd (Nat.pow_dvd_pow p (Nat.succ_le_succ hl)))))
  have inj : Function.Injective f := by
    have eqn (x y : T) (he : f x = f y) (hl : x.1.val ≤ y.1.val) : x = y := by
      obtain ⟨hu,hb⟩ := le x y he hl
      have hx := hl.antisymm hu
      exact Prod.ext (Fin.ext hx) (Fin.ext (Nat.succ.inj (hb hx)))
    intro x y he
    rcases le_total x.1.val y.1.val with hl|hl
    · exact eqn x y he hl
    exact (eqn y x he.symm hl).symm
  have hu := Fintype.card_le_of_injective f inj
  simp only [T,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at hu
  exact h.not_ge hu

end DecimalFixedPoint.Span
