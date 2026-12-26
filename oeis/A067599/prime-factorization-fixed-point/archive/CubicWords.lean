import CubicBound
import PolyWords

/-! # A bound on two repeated words before an unrestricted last prime -/

namespace DecimalFixedPoint.PolyTail

open OeisA67599

variable {m p r q k b c : ℕ}

theorem cubic_words (hp : Balance.Word p b) (hr : Balance.Word r c)
    (ho : Ordered m [p,r,q]) (hf : a (m*(p*r)*q) = m*(p*r)*q)
    (hk : (Nat.digits 10 p).length = k) :
    5*k+1 ≤ 3*(overhead m (a m) 2+b+c+(Nat.digits 10 r).length)
      +(Nat.digits 10 q).length := by
  have hpr := (List.pairwise_cons.mp ho.sorted).1 r (by simp)
  have hk' : k ≤ (Nat.digits 10 r).length := hk ▸ Uniform.shift_mono hpr.le
  let g := (Nat.digits 10 r).length-k
  have hw : shift r = 10^g*10^k := by rw [← pow_add,Nat.sub_add_cancel hk'];rfl
  obtain ⟨i,h₁,h₂,h₃⟩ := Balance.block_of_word (ho.primes p (by simp))
    (show shift p = 1*10^k by rw [one_mul,← hk];rfl) hp
  obtain ⟨j,h₄,h₅,h₆⟩ := Balance.block_of_word (ho.primes r (by simp)) hw hr
  let I : Block := ⟨i,1⟩
  let J : Block := ⟨j,10^g⟩
  have hv : Ready (10^k) [I,J] := by
    intro z hz
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
    rcases hz with rfl|rfl
    · exact ⟨h₃,Nat.one_pos⟩
    · exact ⟨h₆,show 0 < 10^g by positivity⟩
  have he : ps [I,J] = [p,r] := by simp [ps,I,J,h₁,h₄]
  have hh : height m (a m) [I,J] = wordHeight m 2 (b+c) g := by
    simp only [height,budget,wordHeight,cost,widths,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,List.length_cons,List.length_nil,I,J,h₂,h₅,one_mul,mul_one,pow_add 10 b c]
  have ho' : Ordered m (ps [I,J]++[q]) := by rw [he];exact ho
  have hf' : a (m*(ps [I,J]).prod*q) = m*(ps [I,J]).prod*q := by
    simpa only [he,List.prod_cons,List.prod_nil,mul_one] using hf
  have ht := cubic hv rfl ho' hf'
  rw [hh] at ht
  have hu := ht.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (cost_digits _ _ _ _) 3))
  rw [← pow_mul,← pow_add] at hu
  have hd := (Nat.pow_le_pow_iff_right (by decide : 1 < 10)).mp hu
  have he' := Ordered.length_le hv rfl ho'
  unfold g at hd
  omega

#print axioms cubic_words

/-- The second prime may be ten digits longer than the first. -/
theorem example_gap {p r q b c : ℕ} (hp : Balance.Word p b) (hr : Balance.Word r c)
    (ho : Ordered (3^12) [p,r,q]) (hf : a (3^12*(p*r)*q) = 3^12*(p*r)*q)
    (h₁ : (Nat.digits 10 p).length = 1000)
    (h₂ : (Nat.digits 10 r).length = 1010)
    (h₃ : (Nat.digits 10 q).length = 1015) : 308 ≤ b+c := by
  have ht := cubic_words hp hr ho hf h₁
  have he : a (3^12) = 312 := by
    rw [a,if_neg (by decide)]
    simp only [(show Nat.Prime 3 by decide).primeFactorsList_pow]
    decide
  rw [he,h₂,h₃,show overhead (3^12) 312 2 = 11 by decide] at ht
  omega

#print axioms example_gap

end DecimalFixedPoint.PolyTail
