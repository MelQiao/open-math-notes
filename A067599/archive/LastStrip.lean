import LastHeight

/-! # Removing a power of ten from the encoding of an odd number -/

namespace DecimalFixedPoint.Affine

open OeisA67599

variable {M A U i : ℕ} {b : ℤ}

theorem strip_zeros (hm : 2 ≤ M) (ho : ¬2 ∣ M)
    (hd : 10^i ∣ 100*a M) : 31*10^i ≤ 100*a M := by
  let l := M.primeFactorsList.dedup
  have hne : l ≠ [] := by
    obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd (by omega : M ≠ 1)
    have hmem : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpm,by omega⟩
    exact List.ne_nil_of_mem (List.mem_dedup.mpr
      (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hmem))
  let p := l.getLast hne
  let e := M.factorization p
  let u := Tail.code M l.dropLast*shift p+p
  have hp : p ∈ M.primeFactors := Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr
    (List.mem_dedup.mp (List.getLast_mem hne))
  have hp' : 3≤p := by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    have h := Nat.dvd_of_mem_primeFactors hp
    by_contra! h'
    exact ho ((show p=2 by omega) ▸ h)
  have hu : 3≤u := hp'.trans (Nat.le_add_left _ _)
  have he : 0<e := exponent_pos hm hp
  have hl : M.primeFactorsList.dedup = l.dropLast ++ [p] :=
    (List.dropLast_append_getLast hne).symm
  have ha : a M = u*shift e+e := by
    simp only [a, if_neg (not_lt.mpr hm), hl, Nat.primeFactorsList_count_eq,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl
  rw [ha, mul_add, mul_left_comm 100 u] at hd ⊢
  have hs : 100*shift e=10^(2+(Nat.digits 10 e).length) := by rw [pow_add]; rfl
  have hi : i<2+(Nat.digits 10 e).length := by
    by_contra! h
    have dvd : 100*shift e ∣ 10^i := by rw [hs]; exact Nat.pow_dvd_pow _ h
    have hh := (Nat.dvd_add_right (dvd_mul_left _ u)).mp (dvd.trans hd)
    have h₁ := Nat.le_of_dvd (show 0<100*e by omega) hh
    have := lt_shift e
    omega
  have h₁ : 10*10^i≤100*shift e := by
    rw [hs,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) hi
  have h₂ : 10^i∣100*shift e := by rw [hs];exact Nat.pow_dvd_pow _ hi.le
  have h₃ := Nat.le_of_dvd (show 0<100*e by omega)
    ((Nat.dvd_add_right (dvd_mul_of_dvd_right h₂ u)).mp hd)
  have h₄ := Nat.mul_le_mul hu h₁
  omega

theorem last_decimal (hg : Good M) (hb : b.natAbs.Coprime 10)
    (hz : lastValue M A U i b=0) : 10^i ∣ 100*A := by
  have h : (10:ℤ)^i ∣ 100*(M:ℤ)^2*A*b^2 := by
    refine ⟨10*((M:ℤ)+100)*U*b-U^2,?_⟩
    unfold lastValue at hz
    linear_combination hz
  have ht := Int.natAbs_dvd_natAbs.mpr h
  simp only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast,
    show (10:ℤ).natAbs=10 from rfl,show (100:ℤ).natAbs=100 from rfl] at ht
  have hm : M.Coprime 10 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hg.1).symm.mul_right
      ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hg.2).symm
  have hu : (10^i).Coprime (M^2*b.natAbs^2) :=
    ((hm.symm.pow_right 2).mul_right (hb.symm.pow_right 2)).pow_left i
  apply hu.dvd_of_dvd_mul_right
  convert ht using 1
  ring

theorem no_last_value (hm : 2200<M) (hg : Good M) (hu : 0<U)
    (hb : b.natAbs.Coprime 10) : lastValue M (a M) U i b ≠ 0 := by
  intro hz
  have hs := strip_zeros (by omega : 2≤M) hg.1 (last_decimal hg hb hz)
  have ht : 0<10^i := by positivity
  have he := last_eval M (a M) U i b
  rw [hz,mul_zero] at he
  have hm' : 0<M := by omega
  have hh := (split_interval hm' (by omega) (by positivity) he).1
  have hl : 31*10^i*M^2 ≤ 25*(10^i*(M+100)^2) := by
    calc
      _ ≤ 100*a M*M^2 := Nat.mul_le_mul_right _ hs
      _ = 25*(4*M^2*a M) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hh
  have hf : 31*M^2 ≤ 25*(M+100)^2 := by
    apply Nat.le_of_mul_le_mul_left _ ht
    nlinarith only [hl]
  nlinarith

end DecimalFixedPoint.Affine
