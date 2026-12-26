import CutWidth
import PeriodPlus
import Length

/-! # An effective gap proportional to the length for boundedly many simple factors -/

namespace DecimalFixedPoint.Progression

open OeisA67599 Length

variable {q m t i h b g C : ℕ}

theorem prefix_size (hm : 2 ≤ m) (hq : q.Prime) (hmax : ∀ p ∈ m.primeFactors, p < q)
    (ha : a (m*q) = m*q) (ht : few (m*q) 2 = t+1) (hi : ∀ p ∈ m.primeFactors, p < 10^i) :
    (Nat.digits 10 (m-10)).length ≤ 95+16*(t+1)+t*i := by
  have hn : 2 ≤ m*q := hm.trans (Nat.le_mul_of_pos_right m hq.pos)
  have hm₀ : m ≠ 0 := by omega
  have he : (m*q).factorization q=1 := by
    have h : ¬q ∣ m := fun hd => (lt_irrefl q) (hmax q (Nat.mem_primeFactors.mpr ⟨hq,hd,hm₀⟩))
    rw [Nat.factorization_mul hm₀ hq.ne_zero,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h,hq.factorization_self,zero_add]
  have hq' : q ∈ once (m*q) := by
    refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,dvd_mul_left _ _,by omega⟩,?_⟩
    omega
  have digit : m*q%10=1 := by
    have eq := ha
    rw [append_prime hm hq hmax] at eq
    omega
  have hcard : ((once (m*q)).erase q).card=t := by
    rw [Finset.card_erase_of_mem hq']
    change (once (m*q)).card=t+1 at ht
    omega
  have aux (p : ℕ) (hp : p ∈ (once (m*q)).erase q) :
      p^(m*q).factorization p ≤ 10^i := by
    obtain ⟨hne,hp'⟩ := Finset.mem_erase.mp hp
    obtain ⟨hf,hf'⟩ := Finset.mem_filter.mp hp'
    have := exponent_pos hn hf
    rw [show (m*q).factorization p=1 by omega,pow_one]
    have hp₀ := Nat.prime_of_mem_primeFactors hf
    rcases hp₀.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hf) with hl|hr
    · exact (hi p (Nat.mem_primeFactors.mpr ⟨hp₀,hl,hm₀⟩)).le
    exact False.elim (hne ((Nat.prime_dvd_prime_iff_eq hp₀ hq).mp hr))
  have hb := Finset.prod_le_prod' (s:=(once (m*q)).erase q) aux
  rw [Finset.prod_const,hcard,← pow_mul,mul_comm i t] at hb
  have hf := Nat.prod_primeFactors_pow_factorization (by omega : m*q ≠ 0)
  rw [← separate (m*q) (fun p => p^(m*q).factorization p),
    ← Finset.prod_erase_mul _ (fun p => p^(m*q).factorization p) hq',he,pow_one,← mul_assoc] at hf
  have hv := (Nat.eq_of_mul_eq_mul_right hq.pos hf).symm
  have hs := coprime_repeated_part_lt hn ha digit
  rw [ht] at hs
  have hu := Nat.mul_lt_mul_of_lt_of_le hs hb (by positivity)
  rw [←pow_add] at hu
  change repeatedPart (m*q) * _ = m at hv
  rw [hv] at hu
  exact (Nat.digits_length_le_iff (b:=10) (by decide) _).mpr (by omega)

theorem proportional {b C t i h g : ℕ}
    (hb : b ≤ C+t*i) (hg : h ≤ b+g) (hi : i^2 ≤ (4+3*g)*i+2*g*h) :
    b ≤ 2*C+4*t+(2*t^2+3*t+1)*g := by
  by_contra! he
  let x := t*i
  have hx : b ≤ C+x := hb
  have hu : 2*t^2*g < x := by
    have h₀ := Nat.mul_le_mul_right g (by omega : 2*t^2 ≤ 2*t^2+3*t+1)
    omega
  have h₁ := Nat.mul_le_mul_left (t^2) hi
  have h₂ := Nat.mul_le_mul_left (2*t^2*g) (show h ≤ x+(C+g) by omega)
  have h₃ := Nat.mul_le_mul_right (C+g) hu.le
  have h₄ : (2*C+4*t+(2*t^2+3*t+1)*g)*x < (C+x)*x :=
    Nat.mul_lt_mul_of_pos_right (he.trans_le hx) (by omega)
  dsimp [x] at h₂ h₃ h₄
  nlinarith only [h₁,h₂,h₃,h₄]


/-- A bound valid at every size, with no restriction on the other multiplicities. -/
theorem support_gap (hm : 2 ≤ m) (hq : q.Prime) (hmax : ∀ p ∈ m.primeFactors, p < q)
    (ha : a (m*q) = m*q) (ht : few (m*q) 2 = t+1) :
    let b := (Nat.digits 10 (m-10)).length
    b ≤ 222+36*t+(2*t^2+3*t+1)*(period m+1-b) := by
  obtain ⟨hl,_,d,_,_,_,hd,_⟩ := (fixed_iff hm hq hmax).mp ha
  let b := (Nat.digits 10 (m-10)).length
  let h := period m
  let g := h+1-b
  have h₀ : 10*a m < m-10 := by omega
  have h₁ : b+2 ≤ h := period_plus hd h₀
  have hh : 0 < h := by omega
  obtain ⟨V,hV⟩ := order_iff.mp (dvd_refl h)
  have hv : (m-10)*V+1=10^h := by
    rw [← hV,Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
  have hv' : V ≤ 10^g := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < m-10)
    have ht₁ : 10^b ≤ 10*(m-10) := shift_le (by omega)
    have hg : h+1=b+g := by unfold g;omega
    have hv₀ : 10*10^h ≤ 10*((m-10)*10^g) := by
      rw [mul_comm 10 (10^h),← pow_succ,hg,pow_add,← mul_assoc 10 (m-10)]
      exact Nat.mul_le_mul_right _ ht₁
    omega
  obtain ⟨p,hp,hlt⟩ := Finset.exists_max_image m.primeFactors
    (fun x => (Nat.digits 10 x).length) (Nat.nonempty_primeFactors.mpr hm)
  let k := (Nat.digits 10 p).length
  have hb : b ≤ 95+16*(t+1)+t*k := by
    apply prefix_size hm hq hmax ha ht
    exact fun y hy => (Nat.digits_length_le_iff (b:=10) (by decide) y).mp (hlt y hy)
  have h₃ : k^2 ≤ (4+3*g)*k+2*g*h := cut_width hd h₀ hh hv hv' hp
  have h₄ := proportional hb (show h ≤ b+g by unfold g;omega) h₃
  change b ≤ 222+36*t+(2*t^2+3*t+1)*g
  omega

end DecimalFixedPoint.Progression
