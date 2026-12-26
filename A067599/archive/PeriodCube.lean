import HexBound
import PeriodLift
import Triple
import BalanceCode

/-! # Effective separation for the last two prime factors of exponent one -/

namespace DecimalFixedPoint.Progression

open OeisA67599

variable {M p q r u h d L J : ℕ}

/-- The full gcd is bounded, including in cases where 10^h is not 1 modulo M*p-10. -/
theorem gcd_cube (hm : 2 ≤ M) (hp : p.Prime) (hmax : ∀ x ∈ M.primeFactors, x < p)
    (hd : fits (M*p) d) (hh : 0<h) (hl : 2*M+100+M*a M < 10^L)
    (hj : 10^J ≤ Nat.gcd (M*p-10) (10^h-1)) : J^3 ≤ 4*L*h^2 := by
  let f := Nat.gcd (M*p-10) (10^h-1)
  have hf : f ∣ 10^h-1 := Nat.gcd_dvd_right _ _
  obtain ⟨j,_,hj',hF⟩ := short_gcd hm hp hmax hd hh
  obtain ⟨l,hl',hlM⟩ := Nat.exists_prime_and_dvd (show M≠1 by omega)
  have hlt : ¬l ∣ 10 := by
    intro he
    have hn := Nat.dvd_sub (dvd_mul_of_dvd_left hlM p) he
    have hd' := Nat.dvd_gcd he hn
    rw [show Nat.gcd 10 (M*p-10)=1 from coprime hd] at hd'
    exact hl'.not_dvd_one hd'
  let c : Fin 3 → ℕ := ![M+100,M,M*a M]
  let x : Fin 3 → ℕ := ![0,h-j,(Nat.digits 10 p).length+1]
  have hs : f ∣ ∑ i, c i*10^(x i) := by
    rw [Fin.sum_univ_three]
    change f ∣ (M+100)*10^0+M*10^(h-j)+M*a M*10^((Nat.digits 10 p).length+1)
    rw [pow_zero,mul_one,pow_succ]
    let B := 10*M*a M*shift p+(M+100)
    have hf' : f ∣ M*10^(h-j)+B*10^h := by
      have hh' : M*10^(h-j)+B*10^h=sparse M p j*10^(h-j) := by
        change M*10^(h-j)+B*10^h=(M+B*10^j)*10^(h-j)
        rw [add_mul M,mul_assoc B,← pow_add,Nat.add_sub_of_le hj']
      rw [hh']
      exact dvd_mul_of_dvd_left hF _
    have hg := Nat.dvd_sub hf' (dvd_mul_of_dvd_right hf B)
    have ht := Nat.one_le_pow h 10 (by decide)
    rw [Nat.mul_sub,mul_one,show M*10^(h-j)+B*10^h-(B*10^h-B)=M*10^(h-j)+B by
      have := Nat.le_mul_of_pos_right B ht;omega] at hg
    convert hg using 1
    unfold B shift
    ring
  refine Sparse.three_terms hf hj hs ?_ hl' hlt ?_ ?_ ?_ hh
  · rw [Fin.sum_univ_three]
    change M+100+M+M*a M < 10^L
    omega
  · change ¬l ∣ M+100
    intro hd₀
    have hn₀ := (Nat.dvd_add_iff_right hlM).mpr hd₀
    exact hlt (hl'.dvd_of_dvd_pow (show l ∣ 10^2 from hn₀))
  · intro i hi
    fin_cases i
    · exact False.elim (hi rfl)
    · exact hlM
    exact dvd_mul_of_dvd_left hlM _
  · rfl

theorem period_cube (hm : 2 ≤ M) (hp : p.Prime) (hmax : ∀ x ∈ M.primeFactors, x < p)
    (hd : fits (M*p) d) (hb : 10*a (M*p) < M*p-10)
    (hl : 2*M+100+M*a M < 10^L) :
    ((Nat.digits 10 p).length+2)^3 ≤ 4*L*(period (M*p))^2 := by
  have hh := (period_bounds hd).1
  apply gcd_cube hm hp hmax hd hh hl
  rw [Nat.gcd_eq_left (order_iff.mp (dvd_refl (period (M*p))))]
  rw [append_prime hm hp hmax] at hb
  have ht := Nat.mul_le_mul_right (shift p) (Balance.code_lower hm)
  rw [pow_add,pow_two]
  change shift p*(10*10) ≤ M*p-10
  omega

/-- The initial prime power in this case is below 10^10. The constant is uniform. -/
theorem triple_cube (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (hpr : p < r) (hrq : r < q) (hu : 1 ≤ u)
    (ha : a (p^u*r*q)=p^u*r*q) :
    ((Nat.digits 10 r).length+2)^3 ≤ 64*(period (p^u*r))^2 := by
  obtain ⟨hu₂,hu',hp',_,_,ht⟩ := Triple.first_power hp hr hq hpr hrq hu ha
  have hm : 2 ≤ p^u := hp.two_le.trans (Nat.le_self_pow (by omega) p)
  have hmax (x : ℕ) (hx : x ∈ (p^u).primeFactors) : x < r := by
    have h := Nat.prime_of_mem_primeFactors hx
    have := (Nat.prime_dvd_prime_iff_eq h hp).mp
      (h.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hx))
    omega
  have hmq (x : ℕ) (hx : x ∈ (p^u*r).primeFactors) : x < q := by
    have h := Nat.prime_of_mem_primeFactors hx
    rcases h.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hx) with h₁|h₂
    · exact (hmax x (Nat.mem_primeFactors.mpr ⟨h,h₁,by omega⟩)).trans hrq
    exact ((Nat.prime_dvd_prime_iff_eq h hr).mp h₂).trans_lt hrq
  have hmr := hm.trans (Nat.le_mul_of_pos_right _ hr.pos)
  obtain ⟨hl,_,_,_,_,_,hd,_⟩ := (fixed_iff hmr hq hmq).mp ha
  apply period_cube (L:=16) hm hr hmax hd (by omega)
  have hc : a (p^u)=p*shift u+u := by
    have hv := encode_pair hp hr hpr hu (by decide : 1≤1)
    rw [pow_one,append_prime hm hr hmax] at hv
    change (a (p^u)*shift r+r)*10+1=((p*shift u+u)*shift r+r)*shift 1+1 at hv
    rw [shift_digit (by decide : 0<1) (by decide)] at hv
    apply Nat.eq_of_mul_eq_mul_right (shift_pos r)
    omega
  have he : a (p^u)+2 ≤ 10^6 := by
    rw [hc]
    by_cases h : u=2
    · rw [h,shift_digit (by decide : 0<2) (by decide)]
      omega
    have h₁ : p < 3000 := by
      by_contra! hlt
      have hg := (Nat.pow_le_pow_left hlt 3).trans (Nat.pow_le_pow_right hp.pos
        (show 3≤u by omega))
      omega
    have h₂ := Nat.mul_le_mul h₁.le (shift_le_hundred hu')
    omega
  have h₀ := Nat.mul_le_mul_left (p^u) he
  rw [mul_add,mul_comm (p^u) 2] at h₀
  omega

end DecimalFixedPoint.Progression
