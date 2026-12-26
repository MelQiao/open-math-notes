import PrefixSieve
import VariablePrefix

/-! # Combining a prescribed divisor of short period with the complementary primes -/

namespace DecimalFixedPoint.Period
open OeisA67599 Progression

theorem plus_one {G D B H A : ℕ} (hA : G*A = 10*B+H) (hB : D ∣ B)
    (hc : D.Coprime G) (hH : D ∣ H+G) : D ∣ A+1 := by
  apply hc.dvd_of_dvd_mul_left
  rw [mul_add,mul_one,hA,add_assoc]
  exact dvd_add (dvd_mul_of_dvd_right hB _) hH

theorem auto_part {A n D d : ℕ} (h10 : 10^n ≡ 1 [MOD D]) (hA : D ∣ A+1)
    (hd : n ∣ d) : D ∣ A*10^d+1 := by
  obtain ⟨i,rfl⟩ := hd
  have he := ((h10.pow i).mul_left A).add_right 1
  rw [one_pow,mul_one,← pow_mul] at he
  exact (he.dvd_iff (dvd_refl _)).mpr hA

theorem combine {m n D j : ℕ} {P : Finset ℕ} {h : ℕ → ℕ}
    (hB : m-10 = D*∏ p ∈ P, p) (hco : D.Coprime (∏ p ∈ P, p))
    (hD : 10^n ≡ 1 [MOD D]) (hA : D ∣ a m+1) (hj : n ∣ j+1)
    (hp : ∀ p ∈ P, p.Prime) (h10 : ∀ p ∈ P, ¬p ∣ 10)
    (he : ∀ p ∈ P, p-1 = 2*h p) (hc : ∀ p ∈ P, (2*n).Coprime (h p))
    (ho : ∀ p ∈ P, h p ∣ orderOf (10 : ZMod p))
    (ht : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → (h p).Coprime (h q))
    (hw : ∀ p ∈ P, ∃ w : ZMod p, (a m : ZMod p)*10^(j+1)*w^2+1 = 0) :
    ∃ k < ∏ p ∈ P, h p, ∀ i : ℕ,
      fits m (j+2*n*(k+(∏ p ∈ P, h p)*i)) := by
  choose! r hr hrr using fun p (u : p ∈ P) =>
    composite_local (hp p u) (h10 p u) (he p u) (dvd_mul_right 2 n) (hc p u) (ho p u) (hw p u)
  have hv : ∀ p ∈ P, h p ≠ 0 := fun p u => Nat.ne_zero_of_lt (hr p u)
  have hpw : Set.Pairwise (P : Set ℕ) (Function.onFun Nat.Coprime h) :=
    fun {p} u {q} v => ht p u q v
  let k := Nat.chineseRemainderOfFinset r h P hv hpw
  refine ⟨k,Nat.chineseRemainderOfFinset_lt_prod r h hv hpw,fun i => ?_⟩
  let z : ℕ := k.val+(∏ p ∈ P, h p)*i
  change m-10 ∣ 10*a m*10^(j+2*n*z)+1
  rw [hB,show 10*a m*10^(j+2*n*z)+1 = a m*10^(j+1+2*n*z)+1 by ring]
  refine hco.mul_dvd_of_dvd_of_dvd (auto_part hD hA
    (dvd_add hj (dvd_mul_of_dvd_left (dvd_mul_left n 2) _))) ?_
  have co : P.toList.Pairwise (Function.onFun Nat.Coprime (fun p : ℕ => p)) := by
    refine P.nodup_toList.pairwise_of_forall_ne ?_
    exact fun p u q v => (Nat.coprime_primes (hp p (Finset.mem_toList.mp u))
      (hp q (Finset.mem_toList.mp v))).mpr
  have hprod := List.prod_toFinset (fun p : ℕ => p) P.nodup_toList
  rw [Finset.toList_toFinset] at hprod
  rw [← Nat.modEq_zero_iff_dvd,hprod]
  apply (Nat.modEq_list_map_prod_iff co).mpr
  intro p v
  have u := Finset.mem_toList.mp v
  have hh := dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem h u) i
  have hr' := (Nat.modEq_zero_iff_dvd.mpr hh).add_left k.val
  rw [add_zero] at hr'
  exact Nat.modEq_zero_iff_dvd.mpr ((hrr p u z).mpr (hr'.trans (k.property p u)))

theorem step_bound {m n D : ℕ} {P : Finset ℕ} {h : ℕ → ℕ}
    (hB : m-10 = D*∏ p ∈ P, p) (he : ∀ p ∈ P, p-1 = 2*h p) :
    D*(2*n*∏ p ∈ P, h p) ≤ 2*n*(m-10) := by
  have hl : ∏ p ∈ P, h p ≤ ∏ p ∈ P, p :=
    Finset.prod_le_prod' fun p u => by have := he p u; omega
  rw [hB,← mul_assoc D,mul_comm D, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl)

#print axioms combine
#print axioms step_bound

end DecimalFixedPoint.Period
