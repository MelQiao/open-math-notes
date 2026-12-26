import Mathlib.FieldTheory.Finite.Basic

/-!
# Short certificates for the gcd of two neighboring quotients

For a common divisor f and denominator b, work modulo b*f.
Both c*10^d = -1 and 10^h = 1 hold in that ring.  For u,x
with d*x = u mod h we may use c^x*10^u = (-1)^x.  For
v,y with d*y = -v mod h we may use c^y = (-1)^y*10^v.
A few Euclidean divisions give short exponents, even when d and
h would give powers of 10 with billions of digits.
-/

namespace DecimalFixedPoint.Neighbors

structure Coeff where
  u : ℕ
  x : ℕ
  v : ℕ
  y : ℕ

/-- Suggest two short relations. Soundness relies only on their checks below. -/
def reduce : ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Coeff
  | 0, _, _, _, _, _ => ⟨0,0,0,0⟩
  | i+1, p, a, q, e, rev =>
    if q ≤ 10*e then
      if rev then ⟨p,a,q,e⟩ else ⟨q,e,p,a⟩
    else reduce i q e (p%q) (a+p/q*e) (!rev)

def gap (a b j : ℕ) : ℕ :=
  if j%2 = 0 then (a-b)+(b-a) else a+b

def check (c b d h : ℕ) (r : Coeff) : Bool :=
  decide (d*r.x % h = r.u % h ∧ (d*r.y+r.v) % h = 0 % h ∧
    Nat.gcd (gap (c^r.x*10^r.u) 1 r.x) (gap (c^r.y) (10^r.v) r.y) = b)

def test (c b d h : ℕ) : Bool :=
  check c b d h (reduce 64 h 0 d 1 false)


variable {n a b c d h i j : ℕ}

private theorem gap_dvd (he : (a : ZMod n) = (-1)^j * b) : n ∣ gap a b j := by
  simp only [neg_one_pow_eq_ite,Nat.even_iff] at he
  unfold gap
  split
  · rename_i hc
    rw [if_pos hc,one_mul] at he
    have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
    rcases le_total a b with hab | hba
    · rw [Nat.sub_eq_zero_of_le hab,zero_add]
      exact (Nat.modEq_iff_dvd' hab).mp hm
    · rw [Nat.sub_eq_zero_of_le hba,add_zero]
      exact (Nat.modEq_iff_dvd' hba).mp hm.symm
  · rename_i hc
    rw [if_neg hc,neg_one_mul] at he
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,he,neg_add_cancel]

private theorem exp_eq (hh : (10 : ZMod n)^h = 1) (he : a%h = b%h) :
    (10 : ZMod n)^a = 10^b := by
  have trim (t : ℕ) : (10 : ZMod n)^t = 10^(t%h) := by
    calc
      _ = (10 : ZMod n)^(t%h+h*(t/h)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,hh,one_pow,mul_one]
  rw [trim a,trim b,he]

private theorem sound {r : Coeff} (hc : check c b d h r = true)
    (hh : (10 : ZMod n)^h = 1) (hd : (c : ZMod n)*10^d = -1) : n ∣ b := by
  rw [check,decide_eq_true_eq] at hc
  obtain ⟨hp,hm,hg⟩ := hc
  rw [← hg]
  apply Nat.dvd_gcd
  · apply gap_dvd
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
      Nat.cast_one,mul_one,← exp_eq hh hp,pow_mul,← mul_pow,hd]
  · apply gap_dvd
    rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,← hd,mul_pow,← pow_mul,
      mul_assoc,← pow_add,exp_eq hh hm,pow_zero,mul_one]

private theorem start (h : n ∣ c*10^d+1) : (c : ZMod n)*10^d = -1 := by
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_one] at h
  exact eq_neg_of_add_eq_zero_left h

/-- An integral pair of neighbors satisfying the certificate is coprime. -/
theorem coprime (hb : 0 < b) (ht : test c b d h = true)
    (h₀ : b ∣ c*10^(d+h*i)+1) (h₁ : b ∣ c*10^(d+h*(i+1))+1) :
    Nat.Coprime ((c*10^(d+h*i)+1)/b) ((c*10^(d+h*(i+1))+1)/b) := by
  let f := Nat.gcd ((c*10^(d+h*i)+1)/b) ((c*10^(d+h*(i+1))+1)/b)
  have h₀' := start ((Nat.dvd_div_iff_mul_dvd h₀).mp (show f ∣ _ from Nat.gcd_dvd_left _ _))
  have h₁' := start ((Nat.dvd_div_iff_mul_dvd h₁).mp (show f ∣ _ from Nat.gcd_dvd_right _ _))
  rw [Nat.mul_succ,← add_assoc,pow_add,← mul_assoc,h₀',neg_one_mul] at h₁'
  have hh : (10 : ZMod (b*f))^h = 1 := neg_injective h₁'
  rw [pow_add,pow_mul,hh,one_pow,mul_one] at h₀'
  have hd := sound (b := b) (c := c) (d := d) (h := h)
    (r := reduce 64 h 0 d 1 false) ht hh h₀'
  apply Nat.coprime_iff_gcd_eq_one.mpr
  apply Nat.dvd_one.mp
  apply (Nat.mul_dvd_mul_iff_left hb).mp
  rw [mul_one]
  exact hd

theorem periodic (hb : 0 < b) (ht : test c b d h = true)
    (h₀ : b ∣ c*10^d+1) (hs : 10^h ≡ 1 [MOD b]) (t : ℕ) :
    Nat.Coprime ((c*10^(d+h*t)+1)/b) ((c*10^(d+h*(t+1))+1)/b) := by
  have hx (k : ℕ) : b ∣ c*10^(d+h*k)+1 := by
    have hv := (((hs.pow k).mul_left (10^d)).mul_left c).add_right 1
    rw [← pow_mul,← pow_add,one_pow,mul_one] at hv
    exact (hv.dvd_iff (dvd_refl b)).mpr h₀
  exact coprime hb ht (hx t) (hx (t+1))

theorem first (t : ℕ) : Nat.Coprime ((370*10^(666+930*t)+1)/2177)
    ((370*10^(666+930*(t+1))+1)/2177) :=
  periodic (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

theorem second (t : ℕ) : Nat.Coprime ((740*10^(136+199*t)+1)/2391)
    ((740*10^(136+199*(t+1))+1)/2391) :=
  periodic (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

end DecimalFixedPoint.Neighbors
