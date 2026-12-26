import BinomialDigits
import CrossDigits

/-! # Short multiples for a pair of prefix numerators and for their integer quotients -/

namespace DecimalFixedPoint.PowerOrder

variable {A C D E f w N r s i j : ℕ}

/-- A single Euclidean step produces a small multiple of any common divisor. -/
theorem euclidean_shift (hd : f ∣ A*10^D+1) (he : f ∣ C*10^E+1)
    (h : D*r+i=E*s+j) :
    (-1 : ZMod f)^r*(C^s*10^i : ℕ) = (-1 : ZMod f)^s*(A^r*10^j : ℕ) := by
  have eq : (A*10^D)^r*(C^s*10^i)=(C*10^E)^s*(A^r*10^j) := by
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
    calc
      _ = A^r*C^s*10^(D*r+i) := by rw [pow_add];ring
      _ = _ := by rw [h,pow_add];ring
  have sign {x : ℕ} (hx : f ∣ x+1) : (x : ZMod f) = -1 := by
    have := (ZMod.natCast_eq_zero_iff _ _).mpr hx
    rw [Nat.cast_add,Nat.cast_one] at this
    exact eq_neg_iff_add_eq_zero.mpr this
  have hz := congrArg (fun x : ℕ => (x : ZMod f)) eq
  simp only [Nat.cast_mul,Nat.cast_pow,sign hd,sign he] at hz ⊢
  exact hz

private theorem quotient_step {M x b : ℕ} (hb : 0<b) :
    M.gcd ((b*x)%(b*M)/b) = M.gcd x := by
  rw [Nat.mul_mod_mul_left,Nat.mul_div_cancel_left _ hb,Nat.gcd_comm,←Nat.gcd_rec]

/-- Only two small remainders are needed once a multiple M of the gcd is known. -/
theorem quotient_gcd {x y b c M : ℕ} (hb : 0<b) (hc : 0<c)
    (hx : A*10^D+1=b*x) (hy : C*10^E+1=c*y) (hm : x.gcd y ∣ M) :
    let G := M.gcd ((A*10^D+1) % (b*M)/b)
    G.gcd ((C*10^E+1) % (c*G)/c) = x.gcd y := by
  dsimp only
  rw [hx,hy,quotient_step hc,quotient_step hb,Nat.gcd_assoc,Nat.gcd_eq_right hm]

/-- A positive short exponent cannot produce a new numerator with primitive coefficient. -/
theorem primitive_shift (ha : 0<A) (hc : 0<C) (ha' : A≤10^w) (hc' : C≤10^w)
    (hd : f ∣ A*10^D+1) (he : f ∣ C*10^E+1) (hf : 10^(D-2)≤f)
    (hn : w*N+w+5≤D) (hh : E<D*N)
    (hp : ∀ v k : ℕ, C*10^E=v^k → k≤1) :
    C*10^E=A*10^D := by
  have ht : A^N ≤ 10^(w*N) := by rw [pow_mul]; exact Nat.pow_le_pow_left ha' _
  have hb : C*10^(D-w-3)+1*A^N*10^(w+2) < f := by
    have hx : C*10^(D-w-3) ≤ 10^(D-3) := by
      apply le_trans (Nat.mul_le_mul_right _ hc')
      rw [←pow_add,show w+(D-w-3)=D-3 by omega]
    have hy : 1*A^N*10^(w+2) ≤ 10^(D-3) := by
      rw [one_mul]
      apply le_trans (Nat.mul_le_mul_right _ ht)
      rw [←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    apply lt_of_lt_of_le _ hf
    rw [show D-2=D-3+1 by omega,pow_succ 10 (D-3)]
    have : 0 < 10^(D-3) := by positivity
    omega
  have h2 := Nat.pow_le_pow_right (by decide : 0<10) (show 1≤D-2 by omega)
  rw [pow_one] at h2
  obtain ⟨k,_,⟨t,ht'⟩,heq⟩ := binomial_sum ha hd (by decide : 0<1) hc hh (by omega)
    hb (by omega) he
  rw [one_mul] at heq
  have := hp _ _ heq
  rw [show k=1 by omega,pow_one] at heq
  exact heq

set_option exponentiation.threshold 5300 in
theorem million_extended (ha : 0<A) (hc : 0<C) (hd₀ : 0<D)
    (ha' : A≤10^14) (hc' : C≤10^14)
    (hd : f ∣ A*10^D+1) (he : f ∣ C*10^E+1)
    (hle : D≤E) (hu : E≤1000001)
    (hp : ∀ v k : ℕ, C*10^E=v^k → k≤1)
    (hne : A*10^D ≠ C*10^E) :
    f ≤ 2*10^5291 := by
  by_cases ht : 5292≤E
  · exact Diamond.separate (w:=14) (t:=189) (z:=0) ha hc hd₀ ha' hc' hd he hle ht
      (by omega) hp hne
  by_cases hl : 392≤E
  · have hx := Diamond.separate (w:=14) (t:=14) (z:=0) ha hc hd₀ ha' hc' hd he hle hl
      (by omega) hp hne
    exact hx.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right
      (by decide : 0 < 10) (by decide : 2*(14*14+0)-1 ≤ 5291)))
  apply (Nat.le_of_dvd (by positivity) he).trans
  rw [two_mul]
  apply Nat.add_le_add _ (Nat.one_le_pow _ _ (by decide))
  apply (Nat.mul_le_mul_right _ hc').trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end DecimalFixedPoint.PowerOrder

