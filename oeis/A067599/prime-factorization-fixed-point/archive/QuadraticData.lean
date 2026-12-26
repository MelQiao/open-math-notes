import QuadraticBound

/-! # Four explicit norm witnesses for the two integer quotients -/

namespace DecimalFixedPoint.DecimalLift

variable {d B t q r : ℤ} {f h a b : ℕ} {β z : Zsqrtd d}

structure Witness (B r : ℤ) (h a b : ℕ) (β : Zsqrtd d) : Prop where
  neg : d ≤ -2
  base : B ≠ 0
  exp : h ≠ 0
  eq : β.norm=B^h
  gcd : B.gcd β.im=1
  root : B ∣ β.im-β.re*r
  unit_re : 20 ∣ (β^20-1).re
  unit_im : 20 ∣ (β^20-1).im
  v2 : ¬(2:ℤ)^(a+1) ∣ (β^20-1).norm
  v5 : ¬(5:ℤ)^(b+1) ∣ (β^20-1).norm
  digits : a < 16 ∧ b < 16

theorem Witness.bound (w : Witness B r h a b β) (hp : Prime q) (hf : f ≠ 0)
    (ht : 1-d*t^2=B*q) (hn : z.norm=q^f) (hy : ¬q ∣ z.im)
    (hc : IsCoprime q B) (ha : 10^16 ∣ t) (hr : r ≡ t [ZMOD B]) :
    part (z-1).norm ∣ (2^a*5^b)*f^2 := by
  have he : B ∣ β.im-β.re*t :=
    ((Int.ModEq.refl β.im).sub (hr.mul_left β.re)).dvd_iff.mp w.root
  have hu : 20 ∣ β^20-1 := by
    obtain ⟨x,hx⟩ := w.unit_re
    obtain ⟨y,hy⟩ := w.unit_im
    refine ⟨⟨x,y⟩,?_⟩
    apply Zsqrtd.ext
    · rw [hx]
      change 20*x=20*x+d*0*y
      ring
    · rw [hy]
      change 20*y=20*y+0*x
      ring
  have h₁ {p e : ℕ} := quadratic_bound (p := p) (e := e) w.neg hp hf w.exp ht hn hy w.base w.eq hc
    (Int.isCoprime_iff_gcd_eq_one.mpr w.gcd) he
    ((by decide : (20:ℤ) ∣ 10^16).trans ha) hu
  have h₂ : (2:ℤ)^(a+1) ∣ t :=
    ((pow_dvd_pow _ w.digits.1).trans (by decide : (2:ℤ)^16 ∣ 10^16)).trans ha
  have h₅ : (5:ℤ)^(b+1) ∣ t :=
    ((pow_dvd_pow _ w.digits.2).trans (by decide : (5:ℤ)^16 ∣ 10^16)).trans ha
  have h₃ := mul_dvd_mul (pow_dvd_pow (2:ℕ) (h₁ (Or.inl rfl) h₂ w.v2))
    (pow_dvd_pow (5:ℕ) (h₁ (Or.inr rfl) h₅ w.v5))
  refine h₃.trans ?_
  rw [pow_add,pow_add,mul_comm 2 (padicValNat 2 f),mul_comm 2 (padicValNat 5 f),
    pow_mul,pow_mul,mul_mul_mul_comm,← mul_pow]
  have h₄ := part_dvd f
  rw [part,padicValInt.of_nat,padicValInt.of_nat] at h₄
  exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd h₄ 2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem seed37even : Witness 2177 1973 2 15 3 (⟨-1153,96⟩ : Zsqrtd (-370)) := by
  constructor <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem seed37odd :
    Witness 2177 729 6 9 4 (⟨8615139983,-295143420⟩ : Zsqrtd (-370)) := by
  constructor <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem seed74even :
    Witness 2391 509 8 8 3 (⟨-23724188012116,1652718704917⟩ : Zsqrtd (-185)) := by
  constructor <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem seed74odd :
    Witness 2391 1477 2 7 4 (⟨-1235,238⟩ : Zsqrtd (-74)) := by
  constructor <;> decide +kernel

#print axioms Witness.bound
#print axioms seed37odd
#print axioms seed74even
#print axioms seed74odd
#print axioms seed37even

end DecimalFixedPoint.DecimalLift
