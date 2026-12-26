import LastHeight

/-! # Short descriptions of the final prime force a quadratic to split -/

namespace DecimalFixedPoint.Affine

open OeisA67599

variable {M i n r q P W f t ℓ s : ℕ}
variable (hm : 2 ≤ M) (hr : r.Prime) (hq : q.Prime) (hrq : r < q)
    (hb : ∀ p ∈ M.primeFactors, p < r) (ha : a (M*r*q)=M*r*q)
    (ht : (Nat.digits 10 q).length=i+(Nat.digits 10 r).length)
    (hw : 0<f) (hp : P<10^n) (hW : W<10^f) (hs : s<10^ℓ)
    (hstart : 0<P ∨ 0<W) (he : q=copies P W f t*10^ℓ+s)
    (hlen : (Nat.digits 10 q).length=n+f*t+ℓ)
    (hsmall : ((Nat.digits 10 M).length+(n+f+ℓ))*2+1 < (Nat.digits 10 r).length)
include hm hr hq hrq hb ha ht hw hp hW hs hstart he hlen hsmall

theorem last_zero :
    ∃ (u : ℕ) (v : ℤ), 0 < u ∧ evalAt M (a M) 1 i 0 u v=0 := by
  obtain ⟨hg,hA,lo,_⟩ := last_two_info hm hr hq hrq hb ha
  obtain ⟨u,v,b,h,hu,hu',hb',_⟩ := description hw hp hW hs hstart he hlen
  have hd : M*q-100*shift q ∣ M+10*shift q*(10*M*a M*shift r+(M+100)) := by
    refine ⟨M*r-10,?_⟩
    rw [mul_comm (M*q-100*shift q),(Triple.two_last_iff hm hr hq hrq hb).mp ha,
      Triple.target]
    ring
  have hm' : 0 < M := by omega
  have hm'' := shift_pos M
  have hbig : 20*(M*10^(n+f+ℓ))^2 < shift r := by
    calc
      _ < 10^2*(shift M*10^(n+f+ℓ))^2 :=
        Nat.mul_lt_mul_of_lt_of_le (by decide)
          (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (lt_shift _).le) _) (by positivity)
      _ ≤ _ := by
        unfold shift
        rw [← pow_add,← pow_mul,← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  have hq' : shift q=10^i*shift r := by unfold shift; rw [ht,pow_add]
  obtain ⟨w,hw',hz⟩ := last_height (by omega) lo hg hr.pos hrq hd hq' h hu hu' hb' hbig
  exact ⟨w,_,hw',hz⟩

theorem last_split :
    (Nat.digits 10 M).length ≤ i+4 ∧ i+5 ≤ 4*(Nat.digits 10 M).length ∧
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x+y=10^(i%2)*10^(i/2)*(M+100) ∧ x*y=10^(i%2)*M^2*a M := by
  obtain ⟨_,hA,lo,hi,_⟩ := last_two_info hm hr hq hrq hb ha
  obtain ⟨u,v,hu,h⟩ := last_zero hm hr hq hrq hb ha ht hw hp hW hs hstart he hlen hsmall
  have hi' := split_interval (by omega) (by omega) hu h
  have hh := split_lengths hA lo hi hi'.1 hi'.2
  exact ⟨hh.1,hh.2,split_scale (by omega) (by omega) hu h⟩

end DecimalFixedPoint.Affine
