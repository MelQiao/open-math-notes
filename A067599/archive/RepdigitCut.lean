import OnesInside
import BalanceCode

/-! # A denominator consisting of a single repeated digit forces a repunit code -/

namespace DecimalFixedPoint.Progression

open OeisA67599 Tiles

variable {m d h s p i : ℕ}

theorem repdigit_cut (hd : fits m d) (hb : 10*a m < m-10) (hh : 0<h)
    (hs : s≤9) (he : m-10=s*series 1 h) :
    series 1 h=10*a m+1 ∧ 9*a m+1=10^(h-1) := by
  obtain ⟨j,k,hj,hj',hk,hk',ha,_⟩ := period_cut hd hb hh he
    (show series 1 h*9+1=10^h by rw [mul_comm,nines])
  rw [show k=1 by omega,one_mul] at ha
  have hu := Nat.mul_le_mul_right (series 1 h) hs
  have ht := nines h
  have hv : h-j=h-1 := by
    by_contra! hn
    have hlt := Nat.pow_le_pow_right (by decide : 0<10) (show h-j+2≤h by omega)
    rw [pow_add] at hlt
    omega
  rw [hv] at ha
  have hw : 10^h=10^(h-1)*10 := by rw [← pow_succ,Nat.sub_add_cancel hh]
  omega

theorem repunit_entry (hm : 2 ≤ m) (hp : p ∈ m.primeFactors)
    (ha : 9*a m+1=10^(h-1)) : p=series 1 (Nat.digits 10 p).length := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  obtain ⟨M,x,S,hS,hA⟩ := prime_position hm hp
  have hs : p*10^x ≤ a m :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left p (M*shift p))).trans (by omega)
  have ht := (Nat.mul_le_mul_right (10^x) (shift_le hp'.pos)).trans_lt
    (by rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left (show p*10^x<10^(h-1) by omega) (by decide))
  rw [shift,← pow_add,mul_comm 10 (10^(h-1)),← pow_succ] at ht
  have hi := Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<10)).mp ht)
  rcases Ones.inner_prime (K:=1) (t:=h) (H:=1) (l:=0) (by decide) (by decide)
    (by rw [one_mul,ha]) hS hA hp' (Nat.zero_le _) hi with h|h
  · exact h.2
  · exact (h.1 rfl).elim

theorem repdigit_prime (hp : p.Prime) (hr : p=series 1 i)
    (hd : p ∣ s*10^h+(90-s)) (hs : s≤9) : p=11 := by
  have hi := index_prime (hr ▸ hp : (series 1 i).Prime)
  have hh : 10^i ≡ 1 [MOD p] := by
    rw [← nines,← hr]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left p 9)).add_right 1
  have ht : 10^h ≡ 10^(h%i) [MOD p] := by
    have hv := (hh.pow (h/i)).mul_left (10^(h%i))
    rw [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at hv
    exact hv
  have hu : s*10^(h%i)+(90-s) ≡ 0 [MOD p] :=
    (((ht.mul_left s).add_right (90-s)).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  by_cases hsmall : i≤3
  · have hl := hi.two_le
    interval_cases i
    · simpa only [show series 1 2=11 from rfl] using hr
    · rw [hr] at hp
      exact False.elim ((by decide : ¬(111:ℕ).Prime) hp)
  have hbig := Nat.pow_le_pow_right (by decide : 0<10) (show 2 ≤ i-2 by omega)
  have h₁ : 9*p+1=10^(i-2)*100 := by
    rw [hr,nines,show 100=10^2 by rfl,← pow_add,Nat.sub_add_cancel (by omega)]
  have hw := Nat.mod_lt h hi.pos
  by_cases hv : h%i+1=i
  · have hc := hu.mul_right 10
    rw [add_mul,mul_assoc,← pow_succ,hv,zero_mul] at hc
    have hl := (((hh.mul_left s).add_right ((90-s)*10)).symm.trans hc)
    rw [mul_one] at hl
    have := Nat.le_of_dvd (show 0<s+(90-s)*10 by omega) (Nat.modEq_zero_iff_dvd.mp hl)
    omega
  have hx := Nat.mul_le_mul hs
    (Nat.pow_le_pow_right (by decide : 0<10) (show h%i ≤ i-2 by omega))
  have := Nat.le_of_dvd (show 0<s*10^(h%i)+(90-s) by omega) (Nat.modEq_zero_iff_dvd.mp hu)
  omega

end DecimalFixedPoint.Progression
