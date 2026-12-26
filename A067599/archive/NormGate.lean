import NormRoot
import NormClimb

/-! # An exponent gap when the whole prefix goes to one root -/

namespace DecimalFixedPoint.NormWheel

open DecimalFixedPoint.Affine

def modulus : ℕ := 46146248403701103337680

variable {M A x y b c n X i : ℕ}

private theorem finish (h : Matches b c n X)
    (h8 : (b,c,n%5040) ∈ seeds) : (b,c,n%modulus) ∈ seeds := by
  have h9 := lift h h8 valid9
  have h10 := lift h h9 valid10
  have h11 := lift h h10 valid11
  have h12 := lift h h11 valid12
  have h13 := lift h h12 valid13
  have h14 := lift h h13 valid14
  have h15 := lift h h14 valid15
  have h16 := lift h h15 valid16
  have h17 := lift h h16 valid17
  have h18 := lift h h17 valid18
  have h19 := lift h h18 valid19
  have h20 := lift h h19 valid20
  have h21 := lift h h20 valid21
  exact h21

theorem residue (h : Matches b c n X) (hb : 0 < b) (hc : 0 < c)
    (hbc : b*c ≤ 100) (hg : b.gcd 100 = c.gcd 100) : n%modulus ≤ 4 := by
  have hs : (b,c,n%modulus) ∈ seeds := finish h (start h (begin_lift hb hc hbc hg))
  have ht : seeds.all (fun t => decide (t.2.2 ≤ 4)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ht _ hs)

theorem forced_gap (hg : Good M) (hm : 2200<M) (hl : 100*A<M)
    (hx : 0 < x) (hy : 0 < y)
    (hs : x+y=10^(i%2)*10^(i/2)*(M+100)) (hp : x*y=10^(i%2)*M^2*A)
    (hd : M^2 ∣ x) :
    modulus ≤ i/2+2 ∧ (i/2+2)%modulus ≤ 4 := by
  obtain ⟨hj,b,c,X,hb,hc,hbc,ht,he⟩ := single_root hg hm hl hx hy hs hp hd
  have h := residue he hb hc hbc ht
  refine ⟨?_,h⟩
  by_contra! hlt
  rw [Nat.mod_eq_of_lt hlt] at h
  omega

theorem separated (hg : Good M) (hm : 2200<M) (hl : 100*A<M)
    (hx : 0 < x) (hy : 0 < y)
    (hs : x+y=10^(i%2)*10^(i/2)*(M+100)) (hp : x*y=10^(i%2)*M^2*A)
    (hi : i/2+2 < modulus) : ¬M^2 ∣ x ∧ ¬M^2 ∣ y := by
  constructor
  · exact fun h => hi.not_ge (forced_gap hg hm hl hx hy hs hp h).1
  intro h
  rw [add_comm x] at hs
  rw [mul_comm x] at hp
  exact hi.not_ge (forced_gap hg hm hl hy hx hs hp h).1

end DecimalFixedPoint.NormWheel
