import ClearTail

/-! # Recover the actual cofactor from a sparse multiple -/

namespace DecimalFixedPoint.Clear

open OeisA67599 Progression

variable {m n q b D L K G H Q : ℕ}

/-- A multiple that is small at both ends forces the last prime to occur once,
and its cofactor is uniquely determined by the multiplier and the final digits. -/
theorem recover (hn : 2 ≤ n) (ha : a n = n) (hL : 1 ≤ L)
    (hb : 0 < b) (hb' : b < 10^L) (hk : 0 < K) (hk' : K < 10^L) (hg : G < 10^L)
    (he : b*n = K*10^D+G) (hs : threshold (few n 2) L ≤ D) :
    b < G ∧ ∃ m q, n = m*q ∧ 2 ≤ m ∧ Nat.Prime q ∧ (∀ p ∈ m.primeFactors, p < q) ∧
      (m-10)*G = b*m ∧ m-10 ∣ b := by
  have hd : L ≤ D := by
    unfold threshold at hs
    nlinarith only [hs,Nat.zero_le (few n 2),Nat.zero_le ((few n 2)^2*L)]
  have hlow := (size hb hk hk' hg hd he).1
  obtain ⟨m,q,rfl,hm,hq,hmax⟩ := single_tail hn ha hL hb' (by omega : threshold _ L ≤ D+1) hlow
  obtain ⟨R,hr,hr'⟩ := head_bound hm hq hmax ha hL hs (by
    intro p hp
    let k := (Nat.digits 10 p).length
    exact (earlier hm hq hmax ha hb hb' hk hk' hg hd he hp).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right k (by omega : 4*L+2 ≤ 6*L+1)) _))
  obtain ⟨h,h₁,h₂⟩ := identify hm hq hmax ha hb hb' hg he hlow hr (by omega)
  exact ⟨h,m,q,rfl,hm,hq,hmax,h₁,h₂⟩

/-- No assumption of primitivity or a preferred parsing of the number is needed. -/
theorem honest (hm : 10 < m) (hm' : m < 10^H) (hH : 1 ≤ H) (hA : 0 < a m) (hA' : a m < m)
    (hq : 0 < Q) (he : (m-10)*Q = a m*10^D+1)
    (ha : a (m*Q) = m*Q) (hs : threshold (few (m*Q) 2) (2*H) ≤ D) :
    Q.Prime ∧ ∀ p ∈ m.primeFactors, p < Q := by
  have hn : 2 ≤ m*Q := le_trans (by omega : 2 ≤ m) (Nat.le_mul_of_pos_right m hq)
  have hb := hm'.trans_le (Nat.pow_le_pow_right (by decide : 0 < 10) (show H ≤ 2*H by omega))
  have hk : m*a m < 10^(2*H) := by
    rw [two_mul,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le hm' (hA'.trans hm').le (by positivity)
  have hh : (m-10)*(m*Q) = m*a m*10^D+m := by
    rw [mul_left_comm,he]
    ring
  obtain ⟨_,r,p,hproduct,hr,hp,hmax,hc,_⟩ := recover hn ha (by omega : 1 ≤ 2*H)
    (by omega : 0 < m-10) (by omega) (by positivity : 0 < m*a m) hk hb hh hs
  have hr' : 10 < r := by
    by_contra! h
    have := Nat.mul_pos (by omega : 0 < m-10) (by omega : 0 < r)
    rw [Nat.sub_eq_zero_of_le h,zero_mul] at hc
    omega
  have h₁ := Nat.sub_add_cancel hr'.le
  have h₂ := Nat.sub_add_cancel hm.le
  have h₃ : r = m := by
    nlinarith only [hc,congrArg (fun x => m*x) h₁,congrArg (fun x => r*x) h₂]
  subst r
  have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) hproduct
  rwa [this, and_iff_left hmax]

end DecimalFixedPoint.Clear
