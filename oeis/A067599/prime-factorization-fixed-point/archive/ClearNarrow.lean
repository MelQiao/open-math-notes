import ClearDigit

/-! # A bound for each prime except the largest when the offset is negative -/

namespace DecimalFixedPoint.Clear

open OeisA67599 Progression

variable {n m q p b D L K G : ℕ}

theorem narrow (hn : 2 ≤ n) (ha : a n = n) (hL : 1 ≤ L) (hb : 0 < b) (hb' : b < 10^L)
    (hk : K < 10^L) (hg : 0 < G) (hg' : G < 10^L) (he : b*n+G = K*10^D)
    (hd : L ≤ D) (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hlt : p < q) :
    let k := (Nat.digits 10 p).length
    k*k ≤ (6*L+1)*k+4*L*D := by
  let k := (Nat.digits 10 p).length
  let i := (Nat.digits 10 q).length
  let T := D/k+1
  have h₀ : 0 < k := (Nat.lt_digits_length_iff (b:=10) (by decide) p).mpr
    (by rw [pow_zero]; exact (Nat.prime_of_mem_primeFactors hp).pos)
  have h₁ : k ≤ i := (Nat.digits_length_le_iff (b:=10) (by decide) p).mpr (hlt.trans (lt_shift q))
  change k*k ≤ (6*L+1)*k+4*L*D
  by_contra! h
  have hw : 2*L+4*L*T+1 < k := by
    by_contra! hw'
    have hi := Nat.mul_le_mul_right k hw'
    have hj := Nat.mul_le_mul_left (4*L) (Nat.div_mul_le_self D k)
    unfold T at hi
    nlinarith only [hi,hj,h]
  have ht : D/i+1 ≤ T := Nat.succ_le_succ (Nat.div_le_div_left h₁ h₀)
  obtain ⟨V,u,v,j,h₁',hj,hj',h₁''⟩ := representation hn ha hL hb hb' hk hg hg' he hd hp rfl
    (le_refl T) hw
  obtain ⟨W,x,y,l,h₂',hl,hl',h₂''⟩ := representation hn ha hL hb hb' hk hg hg' he hd hq rfl
    ht (hw.trans_le h₁)
  exact hlt.ne (unique h₁' h₂' (by positivity) hj hj' hl hl' hg h₁'' h₂'')

end DecimalFixedPoint.Clear

