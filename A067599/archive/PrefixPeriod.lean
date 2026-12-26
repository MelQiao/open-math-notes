import PrefixPrime
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Algebra.Ring.GeomSum

/-! # A geometric sum whose prime divisors all split the same quadratic -/

namespace DecimalFixedPoint.Period

def block (t : ℕ) := 1+(C-1)*t
def width (t : ℕ) := block t*C^2
def denom (t : ℕ) := ∑ i ∈ Finset.range (C^2), (10^block t)^i

theorem divides (t : ℕ) : denom t ∣ 10^width t-1 := by
  refine ⟨10^block t-1, ?_⟩
  rw [width, pow_mul, denom, geom_sum_mul_of_one_le (Nat.one_le_pow _ _ (by decide) : 1 ≤ (10:ℕ)^block t)]

theorem rep_eq_one (t : ℕ) : 10^width t ≡ 1 [MOD denom t] :=
  ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide) : 1 ≤ (10:ℕ)^width t)).mpr (divides t)).symm

theorem repeat_class {x r n : ℕ} (hx : (x : ZMod r) = 1) :
    ((∑ i ∈ Finset.range n, x^i : ℕ) : ZMod r) = (n : ZMod r) := by
  simp only [Nat.cast_sum, Nat.cast_pow, hx, one_pow, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one]

theorem denom_three (t : ℕ) : denom t ≡ 1 [MOD 3] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have hx : ((10^block t : ℕ) : ZMod 3) = 1 := by
    rw [Nat.cast_pow, show ((10:ℕ) : ZMod 3) = 1 by decide, one_pow]
  rw [denom, repeat_class hx]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by decide)

theorem base_differs (t : ℕ) : (10:ℕ)^block t % C ≠ 1 := by
  have h := (Nat.ModEq.pow_card_sub_one_eq_one C_prime (by decide : Nat.Coprime 10 C)).pow t
  rw [one_pow,← pow_mul] at h
  have h' := h.mul_left 10
  rw [mul_one,← pow_succ',Nat.add_comm ((C-1)*t)] at h'
  exact fun e => (by decide : 10 % C ≠ 1) ((show 10 % C = 10^block t % C from h'.symm).trans e)

variable {t r : ℕ}

theorem large_order (hr : r.Prime) (hd : r ∣ denom t) : C ∣ r-1 := by
  let : Fact r.Prime := ⟨hr⟩
  let x := ((10^block t : ℕ) : ZMod r)
  have hx : x ≠ 1 := by
    intro he
    have hz : ((denom t : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [denom, repeat_class he] at hz
    have hc := hr.dvd_of_dvd_pow ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    have hrc := (Nat.prime_dvd_prime_iff_eq hr C_prime).mp hc
    have hm : 10^block t ≡ 1 [MOD r] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [Nat.cast_one]; exact he)
    rw [hrc] at hm
    exact base_differs t hm
  have hh := (rep_eq_one t).of_dvd hd
  rw [width,pow_mul] at hh
  have hp : x^(C^2) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh
    rw [Nat.cast_pow,Nat.cast_one] at this
    exact this
  have hx0 : x ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : C^2 ≠ 0)] at hp
    exact zero_ne_one hp
  refine dvd_trans ?_ (ZMod.orderOf_dvd_card_sub_one hx0)
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow C_prime).mp (orderOf_dvd_of_pow_eq_one hp)
  cases j with
  | zero => exact (hx (orderOf_eq_one_iff.mp (hj.trans (pow_zero C)))).elim
  | succ k => rw [hj,pow_succ]; exact dvd_mul_left _ _

theorem larger (hr : r.Prime) (hd : r ∣ denom t) : C < r := by
  have h := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) (large_order hr hd)
  have := hr.one_lt
  omega

theorem disc_square (hr : r.Prime) (hd : r ∣ denom t) : IsSquare (C : ZMod r) := by
  let : Fact r.Prime := ⟨hr⟩
  let : Fact C.Prime := ⟨C_prime⟩
  have hlt := larger hr hd
  have h2 : r ≠ 2 := by
    have : 2 < C := by decide
    omega
  have h0 : ((C:ℤ) : ZMod r) ≠ 0 := by
    rw [Int.cast_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt C_prime.pos hlt
  have hm := (Nat.modEq_iff_dvd' hr.one_lt.le).mpr (large_order hr hd)
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm.symm
  rw [Nat.cast_one] at he
  have hr1 : ((r:ℤ) : ZMod C) = 1 := by rw [Int.cast_natCast,he]
  rw [← Int.cast_natCast, ← legendreSym.eq_one_iff r h0,
    legendreSym.quadratic_reciprocity_one_mod_four (by decide : C%4=1) h2,
    legendreSym.eq_one_iff C (by rw [hr1]; exact one_ne_zero), hr1]
  exact ⟨1,(one_mul _).symm⟩

#print axioms denom_three
#print axioms large_order
#print axioms disc_square

end DecimalFixedPoint.Period
