import OnesEdge

/-! # An effective lower bound on the excess length of a repunit cofactor -/

namespace DecimalFixedPoint.Ones

open OeisA67599 BlockSpan Tiles

variable {m p q t l K : ℕ}

private def charge (t l K p : ℕ) :=
  let i := (Nat.digits 10 p).length
  if K%9=1 then
    if p=series 1 i ∧ i≤l+1 then i+exponentPlaces t l else 0
  else if p=K%9 then 1+exponentPlaces t l else 0

private theorem total (m t l K : ℕ) :
    ∑ p ∈ m.primeFactors, charge t l K p ≤ allowance m t l K := by
  by_cases h : K%9=1
  · let s := m.primeFactors.filter fun p =>
      p=series 1 (Nat.digits 10 p).length ∧ (Nat.digits 10 p).length≤l+1
    let g := fun p => (Nat.digits 10 p).length
    have h₁ : Set.InjOn g ↑s := by
      intro p hp q hq he
      have h₁ : p=series 1 (g p) := (Finset.mem_filter.mp hp).2.1
      have h₂ : q=series 1 (g q) := (Finset.mem_filter.mp hq).2.1
      exact h₁.trans ((congrArg (series 1) he).trans h₂.symm)
    have h₂ : s.image g ⊆ indices m l := by
      intro i hi
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hp,hp₁,hp₂⟩ := Finset.mem_filter.mp hp
      have hp' : p=series 1 (g p) := hp₁
      have hi := index_prime (hp' ▸ Nat.prime_of_mem_primeFactors hp)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi.two_le,hp₂⟩,?_⟩
      rw [← hp']
      exact ⟨Nat.prime_of_mem_primeFactors hp,Nat.dvd_of_mem_primeFactors hp⟩
    have hs := Finset.sum_le_sum_of_subset (f:=fun i => i+exponentPlaces t l) h₂
    rw [Finset.sum_image h₁] at hs
    unfold s at hs
    rw [Finset.sum_filter] at hs
    simpa only [charge,h,if_true,allowance,g] using hs
  have hb : ∑ p ∈ m.primeFactors, charge t l K p = ∑ p ∈ m.primeFactors with p=K%9,
      (1+exponentPlaces t l) := by simp only [Finset.sum_filter,charge,h,if_false]
  have hs : (m.primeFactors.filter fun p => p=K%9) ⊆ {K%9} := by
    intro p hp
    exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hp).2
  rw [hb,allowance,if_neg h]
  exact (Finset.sum_le_sum_of_subset (f:=fun _ => 1+exponentPlaces t l) hs).trans
    (le_of_eq (Finset.sum_singleton _ _))

theorem excess (hk : 0<K) (hk' : K<10^l) (hm : 2 ≤ m) (ht : 2≤t)
    (hmax : ∀ p ∈ m.primeFactors, p<10^t)
    (h₀ : m=K*10^t+1) (he : 90*a m+(K+9)=K*10^t) :
    t ≤ 1+l+2*edge t l+allowance m t l K := by
  have hb (p : ℕ) (hp : p ∈ m.primeFactors) : size m p ≤ edge t l :=
    edge_bound hk hk' hm hp h₀ he
      ((Nat.digits_length_le_iff (b:=10) (by decide) _).mpr (hmax p hp))
  obtain ⟨H,hh,hh',hhk,he'⟩ := shrink hk' (by omega) he
  unfold Nat.ModEq at hhk
  have hf (p : ℕ) (hp : p ∈ m.primeFactors) (P x S : ℕ) (hS : S<10^x)
      (hA : a m=(P*shift p+p)*10^x+S) (hl : l≤x)
      (hx : (Nat.digits 10 p).length+x≤t-1) : size m p ≤ charge t l K p := by
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hv := exponent hm hp (scale hk hk' h₀ he).1
    rcases inner_prime hh hh' he' hS hA hp' hl hx with ⟨hi,hr⟩ | ⟨hi,hu,hpH⟩
    · have hd := Nat.dvd_of_mem_primeFactors hp
      rw [h₀] at hd
      have hr' := repunit_short hp' hr hd hk'
      simp only [size,charge,if_pos (show K%9=1 by omega),if_pos (And.intro hr hr')]
      omega
    have hn : p≠9 := by rintro rfl; exact (by decide : ¬Nat.Prime 9) hp'
    have hp₀ : p=K%9 := by omega
    have hp₁ := (Nat.digits_length_le_iff (b:=10) (k:=1) (by decide) p).mpr
      (show p<10^1 by omega)
    simp only [size,charge,if_neg (show K%9≠1 by omega),if_pos hp₀]
    omega
  have h := cover hm (fits hk ht he) hb hf
  have h' := total m t l K
  omega

theorem repunit_excess (hm : 2 ≤ m) (hq : q.Prime)
    (hmax : ∀ p ∈ m.primeFactors, p<q) (ha : a (m*q)=m*q)
    (hd : 9*q+1=shift q) :
    let t := (Nat.digits 10 q).length
    ∃ K, 0<K ∧ m=K*10^t+1 ∧ K*q=10*a m+1 ∧
      ∀ l, K<10^l → t ≤ 1+l+2*edge t l+allowance m t l K := by
  obtain ⟨K,hk,h₀,h₁⟩ := cofactor hm hq hmax ha hd
  refine ⟨K,hk,h₀,h₁,fun l hl => ?_⟩
  have hq' : q=series 1 (Nat.digits 10 q).length := by
    have hh := nines (Nat.digits 10 q).length
    rw [shift] at hd
    omega
  have ht := index_prime (hq' ▸ hq)
  apply excess hk hl hm ht.two_le (fun p hp => (hmax _ hp).trans (lt_shift q)) h₀
  rw [← shift,← hd]
  linear_combination 9*h₁.symm

end DecimalFixedPoint.Ones
