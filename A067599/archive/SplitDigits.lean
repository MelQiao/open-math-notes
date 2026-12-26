import SplitBound

/-! # Three single primes after a prefix, with the first much larger than it -/

namespace DecimalFixedPoint.Affine

open OeisA67599

variable {B p r q i j u v L : ℕ} {b : ℤ}

private theorem nonzero_large (hb : 2 ≤ B) (hp : p.Prime) (hpb : B^20 ≤ p)
    (hmax : ∀ x ∈ B.primeFactors, x < p)
    (hg : Good (B*p)) (hsize : 100*a (B*p)+100 < B*p)
    (hu : 0 < u) (w : ℤ) : evalAt (B*p) (a (B*p)) 1 i j u w ≠ 0 := by
  intro he
  have ha := append_prime hb hp hmax
  have hl := DecimalFixedPoint.Balance.code_lower hb
  have hB : 3000 < B := by
    apply Nat.lt_of_mul_lt_mul_right (a:=p)
    have hi := Nat.mul_le_mul hl (lt_shift p).le
    omega
  have hp' : 100 < p := lt_of_lt_of_le
    (show 100 < B^1 by rw [pow_one]; omega)
    ((Nat.pow_le_pow_right (by omega) (show 1 ≤ 20 by decide)).trans hpb)
  obtain ⟨z,s,t,hs,ht,hsum,hprod⟩ := split_last hg (by omega) (by omega)
    (by omega) hp hp' hu he
  have hx : 100*(10*a B*shift p+10*p+1) < B*p := by
    rw [show 10*a B*shift p+10*p+1=a (B*p) by rw [ha]; ring]
    omega
  rw [ha,show (a B*shift p+p)*10+1=10*a B*shift p+10*p+1 by ring] at hprod
  let D : ℕ := 10^min (Nat.digits 10 p).length z
  have hD : D=min (shift p) (10^z) := by
    unfold D shift
    rcases le_total (Nat.digits 10 p).length z with h|h
    · rw [min_eq_left h,min_eq_left (Nat.pow_le_pow_right (by decide) h)]
    rw [min_eq_right h,min_eq_right (Nat.pow_le_pow_right (by decide) h)]
  have hdR : D ∣ shift p := pow_dvd_pow _ (min_le_left _ _)
  have hdT : D ∣ 10^z := pow_dvd_pow _ (min_le_right _ _)
  have h : (p:ℤ) < B^20 := Split.limit (r:=p) (B:=B) (C:=a B)
    (s:=s) (t:=t) (T:=10^z) (R:=shift p) (D:=D)
    (by omega) (by omega) (by omega) (by exact_mod_cast lt_shift p)
    (by positivity) (by omega) (by omega) (by exact_mod_cast hD)
    (by exact_mod_cast hdR) (by exact_mod_cast hdT)
    (by exact_mod_cast hsum) (by exact_mod_cast hprod) (by exact_mod_cast hx)
  exact (not_lt_of_ge hpb) (by exact_mod_cast h)

/-- A short template for the middle prime would force a quadratic split. -/
theorem three_digit_bound (hb : 2 ≤ B) (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (hpr : p < r) (hrq : r < q) (hmax : ∀ x ∈ B.primeFactors, x < p)
    (ha : a (B*p*r*q)=B*p*r*q) (hpb : B^20 ≤ p)
    (ht : j+(Nat.digits 10 q).length=i+(Nat.digits 10 r).length)
    (he : (v:ℤ)*r=(u:ℤ)*shift r+b) (hu : 0 < u)
    (hu' : u ≤ L) (hb' : b.natAbs ≤ L) (hv' : v ≤ L) :
    shift r < 11*10^(max i j)*((B*p+10)*L)^2 := by
  have hm := hb.trans (Nat.le_mul_of_pos_right B hp.pos)
  have hm' (x : ℕ) (hx : x ∈ (B*p).primeFactors) : x < r := by
    have hx' := Nat.prime_of_mem_primeFactors hx
    rcases hx'.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hx) with h|h
    · exact lt_trans (hmax x (Nat.mem_primeFactors.mpr ⟨hx',h,by omega⟩)) hpr
    exact ((Nat.prime_dvd_prime_iff_eq hx' hp).mp h).trans_lt hpr
  obtain ⟨hg,hA,lo,_,hc,hd⟩ := last_two_info hm hr hq hrq hm' ha
  refine sharper (d:=1) (by omega) lo hr.pos hc hd ?_ he hu hu' hb' hv'
    (nonzero_large hb hp hpb hmax hg lo (by positivity) _)
  unfold shift
  rw [pow_one,← pow_add,← pow_add,ht]

theorem three_word_bound (hb : 2 ≤ B) (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (hpr : p < r) (hrq : r < q) (hmax : ∀ x ∈ B.primeFactors, x < p)
    (ha : a (B*p*r*q)=B*p*r*q) (hpb : B^20 ≤ p)
    (ht : j+(Nat.digits 10 q).length=i+(Nat.digits 10 r).length)
    {P W f n t ℓ s : ℕ}
    (hf : 0 < f) (hP : P < 10^n) (hW : W < 10^f) (hs : s < 10^ℓ)
    (hstart : 0 < P ∨ 0 < W) (he : r=copies P W f t*10^ℓ+s)
    (hlen : (Nat.digits 10 r).length=n+f*t+ℓ) :
    (Nat.digits 10 r).length ≤ max i j+
      ((Nat.digits 10 (B*p+10)).length+(n+f+ℓ))*2+1 := by
  obtain ⟨u,v,b,h,hu,hu',hb',hv'⟩ := description hf hP hW hs hstart he hlen
  have hh := three_digit_bound hb hp hr hq hpr hrq hmax ha hpb ht h hu hu' hb' hv'
  have hlt : shift r <
      10^(max i j+((Nat.digits 10 (B*p+10)).length+(n+f+ℓ))*2+2) := by
    apply lt_of_lt_of_le hh
    calc
      _ ≤ 10^2*10^(max i j)*(shift (B*p+10)*10^(n+f+ℓ))^2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide))
          (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (lt_shift _).le) _)
      _ = _ := by
        unfold shift
        rw [← pow_add,← pow_add,← pow_mul,← pow_add]
        congr 1
        omega
  by_contra! hbad
  exact hlt.not_ge (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega))

end DecimalFixedPoint.Affine
