import SharedPrefix
import SharedSquare
import SharedEquation
import SharedRound

/-! # An explicit gap between the two last widths for shared primes -/

namespace DecimalFixedPoint.Shared

open OeisA67599

variable {M N A C r s q R S Y k z T j m : ℕ}

private theorem quadratic_gap (hc : Collision M N A C r s q R S Y k z T)
    (hM : 3200 < M) (hN : 3200 < N) (hA : 31 ≤ A) (hC : 31 ≤ C)
    (ha : A ≤ M) (hb : C ≤ N) (hm : M ≤ 20000*A)
    (hne : N ≠ M) (hS : 1 ≤ S) (hY : 0 < Y) (hs : 10 < N*s) (hj : 2 ≤ j)
    (hT : 100*((M*N)^9)^3 ≤ T)
    (h₁ : ((M*N)^9)^(4*j)*S ≤ T^j) (h₂ : ((M*N)^9)^(4*j)*T^j ≤ T^2*S)
    (h₃ : ((M*N)^9)^(4*j) ≤ T) (h₄ : ((M*N)^9)^(8*j-1) < m)
    (hmS : m ∣ S) (hmT : m ∣ T) : False := by
  obtain ⟨hu,_,he⟩ := square_form hc (by omega) (by omega) (by omega) hY hne hs
  obtain ⟨hk,hz,_,hkz,_⟩ := hc
  have hp : 0 < z := by by_contra! h;rw [hz,show z=0 by omega,zero_mul] at hY;omega
  exact exclude_square (M:=(M:ℤ)) (N:=(N:ℤ)) (A:=(A:ℤ)) (C:=(C:ℤ))
    (k:=(k:ℤ)) (z:=(z:ℤ)) (S:=(S:ℤ)) (T:=(T:ℤ)) (m:=(m:ℤ))
    (by exact_mod_cast hM) (by exact_mod_cast hN) (by exact_mod_cast hA) (by exact_mod_cast hC)
    (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hm)
    (by exact_mod_cast hp) (by exact_mod_cast hk) (by exact_mod_cast hkz) (by exact_mod_cast hne)
    (by exact_mod_cast hS) hj (by exact_mod_cast hT)
    (by exact_mod_cast h₁) (by exact_mod_cast h₂) (by exact_mod_cast h₃) (by exact_mod_cast h₄)
    (by exact_mod_cast hmS) (by exact_mod_cast hmT) hu he

/-- Write d for the number of digits of q, and v for that of the penultimate
prime of the smaller fixed point. The conclusion is the integer version of
(d+1-v)^2 ≤ 108*(d+1)*log₁₀(M*N). There is no upper bound on M or N. -/
theorem shared_digits (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hr : Nat.Prime r) (hs : Nat.Prime s) (hq : Nat.Prime q)
    (hMr : ∀ p ∈ M.primeFactors, p < r) (hNs : ∀ p ∈ N.primeFactors, p < s)
    (hrq : r < q) (hsq : s < q) (hlt : N*s < M*r)
    (he : a (M*r*q) = M*r*q) (he' : a (N*s*q) = N*s*q) :
    let d := (Nat.digits 10 q).length
    let v := (Nat.digits 10 s).length
    10^((d+1-v)^2) ≤ (M*N)^(108*(d+1)) := by
  intro d v
  let t := d+1-v
  have hv : v ≤ d :=
    (Nat.digits_length_le_iff (b:=10) (by decide) s).mpr (hsq.trans (lt_shift q))
  have hl : v+t=d+1 := by unfold t;omega
  have ht : 1 ≤ t := by omega
  have hY : 10*shift q=10^t*shift s := by
    change 10*10^d=10^t*10^v
    rw [← pow_succ',← pow_add,Nat.add_comm t,hl]
  obtain ⟨hA,hm,hma,_⟩ := last_two_bounds hM hr hq hMr hrq he
  obtain ⟨hC,hn,_,hn',hmax,hqn⟩ := last_two_bounds hN hs hq hNs hsq he'
  have hX : 1000 ≤ M*N := le_trans (by omega : 1000≤M) (Nat.le_mul_of_pos_right M (by omega))
  have hv' : 10^t ≤ (M*N)^2*10^v :=
    scale_lower hM hN hr hs hq hMr hrq hmax hlt he he' hn' hY
  by_contra! h
  have hu : (M*N)^(108*(v+t)) < 10^(t^2) := by rw [hl];exact h
  obtain ⟨j,m,hj,hT,h₁,h₂,h₃,h₄,hmS,hmT⟩ := stopping_step ht hX hv' hu
  obtain ⟨k,z,T,hc⟩ := collision hM hN hr hs hq hMr hNs hrq hsq hlt he he'
  have hqT : T = 10^t := Nat.eq_of_mul_eq_mul_right (shift_pos s) (hc.2.2.1.symm.trans hY)
  subst T
  by_cases hnM : N=M
  · subst N
    have hS := same_short hc hlt hqn
    have hw : (M*M)^2 ≤ ((M*M)^9)^(8*j-1) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    exact h₄.not_ge ((Nat.le_of_dvd (shift_pos s) hmS).trans (hS.trans hw))
  · exact quadratic_gap hc (by omega) (by omega) hA hC (by omega) (by omega) hma hnM
      (shift_pos s) (Nat.mul_pos (by decide) (shift_pos q)) (by omega)
      hj hT h₁ h₂ h₃ h₄ hmS hmT

end DecimalFixedPoint.Shared
