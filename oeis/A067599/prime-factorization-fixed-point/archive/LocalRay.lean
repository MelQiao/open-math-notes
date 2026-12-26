import AffineHeight

/-! # Local constraints on the lengths of two trailing primes -/

namespace DecimalFixedPoint.Affine

variable {p m M A d h u w i j : ℕ}

def Rescaled (M A d h u w : ℕ) : Prop :=
  Balance d (10^h*M*A*w^(d+1)) (10^h*(M+100)*w^d*u) (M*u^(d+1))

private theorem mu' {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (p : ℕ) :
    (a*b).factorization p = a.factorization p + b.factorization p := by
  simp only [Nat.factorization_mul ha.ne' hb.ne',Finsupp.add_apply]

private theorem pw' (a b p : ℕ) : (a^b).factorization p=b*a.factorization p := by
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]

private theorem val {l t x y z : ℕ} (hx : x=h+(d+1)*t) (hy : y=h+d*t+l)
    (hz : z=(d+1)*l) (hh : 0<h) (hs : min x y ≤ z)
    (hb : Separate (x-min x y) (y-min x y) (z-min x y)) :
    t<l ∧ h=(d+1)*(l-t) := by
  obtain ⟨_,_,hbc⟩ := hb
  simp only [Nat.succ_mul] at *
  have hl : t<l := by
    by_contra! h'
    have := Nat.mul_le_mul_left d h'
    omega
  have := Nat.mul_le_mul_left d hl.le
  rw [Nat.mul_sub]
  omega

private theorem shifts (hp : Axes p m) (hg : Good M) (ha : ¬p ∣ A)
    (hM : 0<M) (hA : 0<A) (hu : 0<u) (hw : 0<w)
    (hh : 0<h) (hb : Rescaled M A d h u w) :
    w.factorization p < u.factorization p ∧
      h=(d+1)*(u.factorization p-w.factorization p) := by
  have hp' : p=2 ∨ p=5 := by rcases hp with h|h <;> omega
  have ht : Nat.factorization 10 p=1 := by
    rcases hp' with rfl | rfl <;> decide +kernel
  have hm := Nat.factorization_eq_zero_of_not_dvd (hg.one hp')
  have hn := Nat.factorization_eq_zero_of_not_dvd (hg.add.one hp')
  have ha' := Nat.factorization_eq_zero_of_not_dvd ha
  obtain ⟨_,_,hc,hs⟩ := Balance.slots hb hp.prime.1 (by positivity) (by positivity) (by positivity)
  unfold cut at hc hs
  refine val ?_ ?_ ?_ hh hc hs <;>
    simp (disch := positivity) only [mu',pw',ht,hm,hn,ha',mul_one,add_zero,zero_add]

/-- If the exponent of ten is positive and p does not divide MA, the
exponent must be a multiple of d+1. Rescaling exhibits two p-units. -/
theorem rescale (hp : Axes p m) (hg : Good M) (ha : ¬p ∣ A)
    (hM : 0<M) (hA : 0<A) (hu : 0<u) (hw : 0<w)
    (hh : 0<h) (hb : Rescaled M A d h u w) :
    ∃ k x y, 0<k ∧ h=(d+1)*k ∧ ¬p ∣ x ∧ ¬p ∣ y ∧
      Balance d (M*A*y^(d+1)) (10^k*(M+100)*y^d*x) (M*x^(d+1)) := by
  obtain ⟨hl,he⟩ := shifts hp hg ha hM hA hu hw hh hb
  let k := u.factorization p-w.factorization p
  let x := ordCompl[p] u
  let y := m^k * ordCompl[p] w
  let g := p^u.factorization p
  have hgu : g*x=u := Nat.ordProj_mul_ordCompl_eq_self u p
  have hgw : g*y=10^k*w := by
    have he' : u.factorization p=k+w.factorization p := (Nat.sub_add_cancel hl.le).symm
    have hc : p^w.factorization p * ordCompl[p] w=w :=
      Nat.ordProj_mul_ordCompl_eq_self w p
    unfold g y
    rw [he',pow_add,← hp.prod,mul_pow]
    linear_combination (p^k*m^k)*hc
  have hpm : ¬p ∣ m := by
    rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have hnd : ¬p ∣ y := by
    intro hyd
    rcases hp.prime.1.dvd_mul.mp hyd with h|h
    · exact hpm (hp.prime.1.dvd_of_dvd_pow h)
    · exact Nat.not_dvd_ordCompl hp.prime.1 hw.ne' h
  refine ⟨k,x,y,Nat.sub_pos_of_lt hl,he,Nat.not_dvd_ordCompl hp.prime.1 hu.ne',hnd,?_⟩
  have hgp := pow_pos hp.prime.1.pos (u.factorization p)
  apply Balance.cancel (T:=g^(d+1)) (pow_pos hgp _)
  unfold Rescaled at hb
  rw [he,mul_comm (d+1),pow_mul] at hb
  change Balance d ((10^k)^(d+1)*M*A*w^(d+1)) ((10^k)^(d+1)*(M+100)*w^d*u)
    (M*u^(d+1)) at hb
  have h₁ := congrArg (fun z : ℕ => z^(d+1)) hgw
  have h₂ := congrArg (fun z : ℕ => z^d) hgw
  rw [mul_pow,mul_pow] at h₁ h₂
  rw [← hgu] at hb
  convert hb using 1
  · linear_combination M*A*h₁
  · linear_combination 10^k*(M+100)*g*x*h₂
  · rw [mul_pow]; ring

end DecimalFixedPoint.Affine

