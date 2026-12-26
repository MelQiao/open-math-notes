import FourLiftSound

/-! # No fixed point 2^u*r*s*q² -/

namespace DecimalFixedPoint.Four
open DecimalFixedPoint.Uniform

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " %ₙ " => Nat.mod
local infixl:70 " /ₙ " => Nat.div

variable {q r s u k a F C D x : ℕ}

def front (u : ℕ) := 2*shift u+u

theorem front_bounds (hu : 2 ≤ u) (hu' : u ≤ 29) :
    front u + 1 ≤ 300 ∧ front u + 1 ≤ 6*2^u := by
  have h : ∀ i : Fin 30, 2 ≤ i.val → 2*pad i.val+i.val+1 ≤ 300 ∧
      2*pad i.val+i.val+1 ≤ 6*2^i.val := by decide +kernel
  rw [front,← pad_eq (by omega : 1 ≤ u) (by omega)]
  exact h ⟨u,by omega⟩ hu

private theorem even_step (q Q F D C x k a M : ℕ) :
    even q Q F D C x (k+1) a M =
      bif Nat.ble (30000000 *ₙ Q) (M *ₙ F) then true else
        let A := 2 *ₙ pad a +ₙ a
        (bif Nat.ble (100000 *ₙ (A +ₙ 1) *ₙ Q) (M *ₙ F) then true
         else bif Nat.beq ((C +ₙ M) %ₙ (Nat.gcd D (2 *ₙ M))) 0 then
             two M A q Q F D C x
         else true) && even q Q F D C x k (a +ₙ 1) (2 *ₙ M) := rfl

private theorem even_false (hr : r.Prime) (hs : s.Prime) (hrs : r < s) (hsq : s < q)
    (hq : q < 10^16) (hu : 2 ≤ u) (hu' : u ≤ 29)
    (ha : a ≤ u) (hk : u < a+k)
    (he : 2^u*F*r*s = D*middle (front u) r s+C)
    (hx : F ∣ x+middle (front u) r s) (hd : D.gcd (2*2^u) ∣ C+2^u)
    (hb : 2^u*F < 100000*(front u+1)*shift q) :
    even q (shift q) F D C x k a (2^a) = false := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    have hy : 2^a*F < 30000000*shift q := by
      have hc := Nat.mul_le_mul_right (shift q) (front_bounds hu hu').1
      have hv := (Nat.mul_le_mul_right F (Nat.pow_le_pow_right (by decide : 0 < 2) ha)).trans_lt hb
      rw [Nat.mul_assoc] at hv
      omega
    simp only [even_step,Bool.cond_eq_ite,Nat.ble_eq,Nat.beq_eq,Nat.add_eq,Nat.mul_eq,rawMod,
      if_neg hy.not_ge]
    rcases ha.eq_or_lt with ht | ht
    · subst a
      rw [pad_eq (by omega) (by omega),← front,if_neg hb.not_ge,if_pos (Nat.mod_eq_zero_of_dvd hd),
        two_false hr hs hrs hsq hq he hx,Bool.false_and]
    rw [← pow_succ',ih ht (by omega),Bool.and_false]

theorem odd_prime {p : ℕ} (hp : p.Prime) (ht : 2 < p) : p%2 = 1 := by
  have := hp.eq_two_or_odd.resolve_left (by omega)
  omega

private theorem filter_even {M z : ℕ} (he : M*F*r*s = D*z+C)
    (ho : F%2=1) (hr : r%2=1) (hs : s%2=1) : D.gcd (2*M) ∣ C+M := by
  have hd : 2 ∣ F*r*s+1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,Nat.mul_mod,Nat.mul_mod F r,ho,hr,hs]
  have ht : 2*M ∣ M*F*r*s+M := by
    rw [show M*F*r*s+M=M*(F*r*s+1) by ring,Nat.mul_comm 2]
    exact Nat.mul_dvd_mul_left M hd
  rw [he,add_assoc] at ht
  exact (Nat.dvd_add_iff_right
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_left D (2*M)) z)).mpr
      (dvd_trans (Nat.gcd_dvd_right _ _) ht)

theorem exclude_square (hc : squareJobs.accept = true)
    (hr : r.Prime) (hs : s.Prime) (hq : q.Prime) (hr2 : 2 < r) (hrs : r < s)
    (hsq : s < q) (hq7 : 7 ≤ q) (hu : 2 ≤ u) (hu' : u ≤ 29)
    (he : 2^u*(q*q)*r*s = 100*shift q*middle (front u) r s + (10*shift q+10*q+2))
    (hb : 2^u*(q*q) < 100000*(front u+1)*shift q) : False := by
  have hq' : q < 2500000 := by
    have hf := (front_bounds hu hu').2
    have hh : q*q < 600000*shift q := by
      apply Nat.lt_of_mul_lt_mul_left (a := 2^u)
      refine hb.trans_le ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hf)).trans ?_)
      ring_nf
      exact le_rfl
    have hq₀ : q < 10000000 := by
      have ht := shift_le hq.pos
      by_contra! h'
      have := Nat.mul_le_mul_right q h'
      omega
    have hq₁ : shift q ≤ 10^7 :=
      Nat.pow_le_pow_right (by decide)
        ((Nat.digits_length_le_iff (b := 10) (k := 7) (by decide) q).mpr hq₀)
    by_contra! h'
    have := Nat.mul_le_mul h' h'
    omega
  have ho := odd_prime hq (by omega)
  have ha : run q = true := ranges_at hc hq7 (by omega) ho hq'
  simp only [run,candidate_true hq,Bool.cond_true,scale_eq hq.pos (by omega),
    Bool.and_eq_true,Nat.beq_eq,Nat.mul_eq,Nat.add_eq,rawMod] at ha
  have hz : q*q ∣ 100*shift q*middle (front u) r s+(10*shift q+10*q+2) := by
    rw [← he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hq2 : 1 < q*q := lt_of_lt_of_le (by decide : 1 < 7*7) (Nat.mul_le_mul hq7 hq7)
  have hx := lift_mod hq2 ha.1 hz
  have hodd : (q*q)%2=1 := by rw [Nat.mul_mod,ho]
  have hd := filter_even he hodd (odd_prime hr hr2) (odd_prime hs (by omega))
  have hf := even_false hr hs hrs hsq (by omega) hu hu' (a := 2) hu
    (by omega : u < 2+30) he hx hd hb
  exact Bool.false_ne_true (hf.symm.trans ha.2)

end DecimalFixedPoint.Four
