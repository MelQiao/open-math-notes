import TileExtract
import Mathlib.Data.Nat.GCD.Basic

/-! # The number of prime divisors when all the digits are ones -/

namespace DecimalFixedPoint.Tiles

open OeisA67599

variable {n i j k p q f t h : ℕ}

/-- The geometric sum with ratio 10^f and t terms. -/
def series (f : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => series f t*10^f+1

theorem series_eq (f t : ℕ) : (10^f-1)*series f t+1=10^(f*t) := by
  induction t with
  | zero => simp [series]
  | succ t ih =>
    rw [series,Nat.mul_succ f t,pow_add,← ih]
    have he := Nat.sub_add_cancel (Nat.one_le_pow f 10 (by decide))
    linear_combination he

theorem nines (t : ℕ) : 9*series 1 t+1=10^t := by
  simpa only [one_mul,show 10^1-1=9 by decide] using series_eq 1 t

theorem combine (f t : ℕ) : series 1 (f*t) = series 1 f * series f t := by
  have he := series_eq f t
  rw [← nines f,Nat.add_sub_cancel,mul_assoc] at he
  have := nines (f*t)
  omega

theorem series_dvd (hd : i ∣ j) : series 1 i ∣ series 1 j := by
  obtain ⟨k,rfl⟩ := hd
  rw [combine]
  exact dvd_mul_right _ _

theorem index_dvd (hd : series 1 i ∣ series 1 j) : i ∣ j := by
  have he : 10^i-1 ∣ 10^j-1 := by
    rw [← nines i,← nines j,Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact Nat.mul_dvd_mul_left _ hd
  rw [Nat.dvd_iff_mod_eq_zero,Nat.pow_sub_one_mod_pow_sub_one] at he
  by_contra h
  have := Nat.one_lt_pow (show j%i≠0 from mt Nat.dvd_of_mod_eq_zero h) (by decide : 1<10)
  omega

theorem index_prime (hp : (series 1 i).Prime) : i.Prime := by
  have h := hp.two_le
  have hi : 2 ≤ i := by
    have := nines i
    by_contra! hi
    have := Nat.pow_le_pow_right (by decide : 0<10) (show i ≤ 1 by omega)
    omega
  refine Nat.prime_def_lt'.mpr ⟨hi,fun j hj hji hd => ?_⟩
  have he := nines i
  have he' := nines j
  have := Nat.pow_le_pow_right (by decide : 0<10) hj
  have := Nat.pow_lt_pow_right (by decide : 1<10) hji
  rcases hp.eq_one_or_self_of_dvd _ (series_dvd hd) with h|h <;> omega

theorem series_mod (hd : p ∣ series 1 i) (j : ℕ) : series i j ≡ j [MOD p] := by
  have he : 10^i ≡ 1 [MOD p] := by
    rw [← nines i]
    simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd 9)).add_right 1
  induction j with
  | zero => exact Nat.ModEq.refl _
  | succ j ih =>
    rw [series]
    simpa only [mul_one] using (ih.mul he).add_right 1

theorem indexes (hn : 2 ≤ n) (ha : a n=n) (he : 9*n+1=10^h)
    (hp : p ∈ n.primeFactors) :
    ∃ i, i.Prime ∧ i ∣ h ∧ p=series 1 i ∧ i≤p := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  let i := (Nat.digits 10 p).length
  have h₁ : p=series 1 i := by
    have := nines i
    have : 9*p+1=10^i := ones_entry hn ha hp'.pos (prime_entry hp) he
    omega
  have h₂ : n=series 1 h := by have := nines h; omega
  have hd := Nat.dvd_of_mem_primeFactors hp
  rw [h₁,h₂] at hd
  refine ⟨i,index_prime (h₁ ▸ hp'),index_dvd hd,h₁,?_⟩
  exact (Nat.digits_length_le_iff (b:=10) (k:=p) (by decide) p).mpr
    (Nat.lt_pow_self (by decide))

private theorem common (hn : 2 ≤ n) (ha : a n=n) (he : 9*n+1=10^h)
    (hi : i.Prime) (hj : j.Prime) (hd : i*j ∣ h)
    (hne : series 1 i ≠ j) (hne' : series 1 j ≠ i) :
    (series j i).Coprime (series i j) := by
  have hh : series 1 (i*j) ∣ n := by
    rw [show n=series 1 h by have := nines h; omega]
    exact series_dvd hd
  refine Nat.coprime_of_dvd fun p hp hc hd' => ?_
  have hv : p ∣ series 1 (i*j) := by
    rw [combine]
    exact dvd_mul_of_dvd_right hd' _
  obtain ⟨k,hk,_,hkp,_⟩ := indexes hn ha he
    (Nat.mem_primeFactors.mpr ⟨hp,hv.trans hh,by omega⟩)
  rw [hkp] at hv
  rcases hk.dvd_mul.mp (index_dvd hv) with h|h
  · rw [(Nat.prime_dvd_prime_iff_eq hk hi).mp h] at hkp
    have hpj : p ∣ j := ((series_mod (show p ∣ series 1 i by rw [hkp]) j).dvd_iff
      (dvd_refl p)).mp hd'
    exact hne (hkp.symm.trans ((Nat.prime_dvd_prime_iff_eq hp hj).mp hpj))
  · rw [(Nat.prime_dvd_prime_iff_eq hk hj).mp h] at hkp
    have hpi : p ∣ i := ((series_mod (show p ∣ series 1 j by rw [hkp]) i).dvd_iff
      (dvd_refl p)).mp hc
    exact hne' (hkp.symm.trans ((Nat.prime_dvd_prime_iff_eq hp hi).mp hpi))

theorem few_ones (hn : 2 ≤ n) (ha : a n=n) (he : 9*n+1=10^h) :
    n.primeFactors.card ≤ 2 := by
  by_contra! hcard
  obtain ⟨q,hq,hmax⟩ := n.primeFactors.exists_max_image id
    (Finset.card_pos.mp (by omega))
  obtain ⟨j,hj,hdj,hq',_⟩ := indexes hn ha he hq
  have hsize : 1 < (n.primeFactors.erase q).card := by
    rw [Finset.card_erase_of_mem hq]
    omega
  obtain ⟨p,hp,hpj⟩ := Finset.exists_mem_ne hsize j
  obtain ⟨hpq,hp'⟩ := Finset.mem_erase.mp hp
  obtain ⟨i,hi,hdi,hp'',hip⟩ := indexes hn ha he hp'
  have hpq' : p < q := lt_of_le_of_ne (hmax p hp') hpq
  have hij : i≠j := by rintro rfl; omega
  have hd := (hi.coprime_iff_not_dvd.mpr
    (mt (Nat.prime_dvd_prime_iff_eq hi hj).mp hij)).mul_dvd_of_dvd_of_dvd hdi hdj
  have hc := common hn ha he hi hj hd (by omega) (by omega)
  have ht : series j i ∣ series 1 i * series i j := by
    rw [← combine,mul_comm i j,combine]
    exact dvd_mul_left _ _
  have ht' := Nat.le_of_dvd (show 0 < series 1 i by have := hi.two_le; omega)
    (hc.dvd_of_dvd_mul_right ht)
  have hx : 10^j ≤ series j i := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hi.two_le
    rw [hk,show 2+k=k+1+1 by omega,series,series]
    exact (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_add_right _ _)
  have := nines j
  omega

end DecimalFixedPoint.Tiles
