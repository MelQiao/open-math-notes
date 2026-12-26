import AffineNormal

/-! # Clearing a possible rational root and taking its two decimal valuations -/

namespace DecimalFixedPoint.Affine

def first (M A d i v : ℕ) := 10^(i+1)*v^d*(10*M*A*v)
def second (M d i u v : ℕ) := 10^(i+1)*v^d*((M+100)*u)
def third (M d j u : ℕ) := 10^j*M*u^(d+1)

def Root (M A d i j u v : ℕ) : Prop :=
  Balance d (first M A d i v) (second M d i u v) (third M d j u)

def Free (M A : ℕ) : Prop := ∀ d i j u v : ℕ,
  1 ≤ d → 0 < u → 0 < v → ¬Root M A d i j u v

variable {l m d C M A i j u v a b p : ℕ}

private theorem mu (ha : 0 < a) (hb : 0 < b) (p : ℕ) :
    (a*b).factorization p=a.factorization p+b.factorization p := by
  simp only [Nat.factorization_mul ha.ne' hb.ne',Finsupp.add_apply]

private theorem power (a b p : ℕ) : (a^b).factorization p=b*a.factorization p := by
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]

theorem Good.add (hg : Good M) : Good (M+100) := by
  obtain ⟨h2,h5⟩ := hg
  constructor <;> omega

theorem Good.one (hg : Good M) (hp : p=2 ∨ p=5) : ¬p ∣ M := by
  rcases hp with rfl|rfl
  · exact hg.1
  · exact hg.2

theorem Good.pow (hg : Good M) (n : ℕ) : Good (M^n) :=
  ⟨fun h => hg.1 (Nat.prime_two.dvd_of_dvd_pow h),
   fun h => hg.2 ((by decide : Nat.Prime 5).dvd_of_dvd_pow h)⟩

theorem Good.odd (hg : Good M) : M%2=1 := by have := hg.1;omega

private theorem vals (hm : 0 < M) (ha : 0 < A) (hu : 0 < u) (hv : 0 < v)
    (hg : Good M) (hp : p=2 ∨ p=5) :
    (first M A d i v).factorization p = (i+1)+d*v.factorization p+(1+A.factorization p+
      v.factorization p) ∧
    (second M d i u v).factorization p = (i+1)+d*v.factorization p+u.factorization p ∧
    (third M d j u).factorization p = j+(d+1)*u.factorization p := by
  have ht : Nat.factorization 10 p = 1 := by
    rcases hp with rfl|rfl <;> decide +kernel
  have hM := Nat.factorization_eq_zero_of_not_dvd (hg.one hp)
  have hH := Nat.factorization_eq_zero_of_not_dvd (hg.add.one hp)
  simp (disch := positivity) only [first,second,third,mu,power,ht,hM,hH,mul_one,zero_add,add_zero,
    and_self]

theorem valuation (hm : 0 < M) (ha : 0 < A) (hu : 0 < u) (hv : 0 < v)
    (hg : Good M) (hlm : Axes l m) (hc : A.factorization l=A.factorization m+C) :
    Linear l m d C (first M A d i v) (second M d i u v) (third M d j u) := by
  have hl : l=2 ∨ l=5 := by rcases hlm with h|h <;> omega
  have hn : m=2 ∨ m=5 := by rcases hlm with h|h <;> omega
  obtain ⟨a,b,c⟩ := vals (i:=i) (j:=j) (d:=d) hm ha hu hv hg hl
  obtain ⟨e,f,g⟩ := vals (i:=i) (j:=j) (d:=d) hm ha hu hv hg hn
  rw [Linear,a,b,c,e,f,g,hc]
  ring

theorem coprime_free
    (hf : ∀ d i j u v : ℕ, 1 ≤ d → 0 < u → 0 < v → u.Coprime v → ¬Root M A d i j u v) :
    Free M A := by
  intro d i j u v hd hu hv h
  let g := u.gcd v
  have hg : 0 < g := Nat.gcd_pos_of_pos_left v hu
  let x := u/g
  let y := v/g
  have hx : g*x=u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)
  have hy : g*y=v := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)
  have hxy : x.Coprime y := Nat.coprime_div_gcd_div_gcd hg
  have hx' : 0 < x := Nat.pos_of_ne_zero (fun he => by rw [he,mul_zero] at hx;omega)
  have hy' : 0 < y := Nat.pos_of_ne_zero (fun he => by rw [he,mul_zero] at hy;omega)
  apply hf d i j x y hd hx' hy' hxy
  apply Balance.cancel (T:=g^(d+1)) (by positivity)
  change Balance _ _ _ _ at h
  rw [← hx,← hy] at h
  convert h using 1 <;> first | rfl | (simp only [first,second,third];ring)

end DecimalFixedPoint.Affine
