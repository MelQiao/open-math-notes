import ShortRatio

/-! # The first prime of a prefix with a short spacing -/

namespace DecimalFixedPoint.ShortPeriod

open OeisA67599 Progression

variable {m d h V w k t p x S : ℕ}

theorem first_block (hm : 2≤ m) :
    ∃ p ∈ m.primeFactors, (∀ z ∈ m.primeFactors, p≤z) ∧
      ∃ x S, S<10^x ∧ a m=p*10^x+S := by
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (by omega : m≠1)
  have hq' : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hd,by omega⟩
  have h₀ (z : ℕ) : z ∈ m.primeFactorsList.dedup ↔ z ∈ m.primeFactors :=
    List.mem_dedup.trans Nat.mem_primeFactors_iff_mem_primeFactorsList.symm
  have ht := (Nat.primeFactorsList_sorted m).pairwise.sublist
    (List.dedup_sublist m.primeFactorsList)
  cases he : m.primeFactorsList.dedup with
  | nil =>
    have hx := (h₀ _).mpr hq'
    simp [he] at hx
  | cons p l =>
    rw [he,List.pairwise_cons] at ht
    have hh (z : ℕ) (hz : z ∈ m.primeFactors) : p≤z := by
      have := (h₀ _).mpr hz
      rw [he,List.mem_cons] at this
      rcases this with rfl|hi
      · exact le_rfl
      exact ht.1 _ hi
    refine ⟨p,(h₀ _).mp (by rw [he];exact List.mem_cons_self),hh,?_⟩
    simp only [a,if_neg (not_lt.mpr hm),he,List.flatMap_cons,List.cons_append,
      List.nil_append,List.foldl_cons]
    have hh := suffix_digits (m.primeFactorsList.count p ::
      l.flatMap (fun r => [r,m.primeFactorsList.count r])) p
    simpa only [List.foldl_cons,concatenateNats,zero_mul,zero_add] using hh

theorem small_head (H : Data m h V w k t) (hp : p.Prime) (hl : p<100)
    (hs : S<10^x) (ha : a m=p*10^x+S) :
    p=100*w/V ∨ p=1000*w/V := by
  obtain ⟨hw,hv,hw',hk,hk',_⟩ := entry H.row
  have hV : 0<V := by omega
  have he := H.ha
  rw [ha,mul_add,← mul_assoc] at he
  have ht : x<t := by
    by_contra! hle
    have h₁ := Nat.mul_le_mul (le_trans (show w≤V by omega)
      (Nat.le_mul_of_pos_right V hp.pos)) (Nat.pow_le_pow_right (by decide : 0<10) hle)
    omega
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le ht.le
  rw [hi,add_comm x,pow_add,← mul_assoc w] at he
  have h₁ : V*p<w*10^i := by
    apply Nat.lt_of_mul_lt_mul_right (a:=10^x)
    rw [← he]
    omega
  have h₂ : w*10^i<V*(p+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=10^x)
    have h' := Nat.mul_le_mul_left V hs
    rw [Nat.mul_succ] at h'
    rw [← he,mul_add V p,mul_one,add_mul]
    omega
  have hi₁ : 2 ≤ i := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0<10) (show i≤1 by omega)
    have := Nat.mul_le_mul_left w this
    have := Nat.le_mul_of_pos_right V hp.pos
    omega
  have hi₂ : i≤3 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0<10) (show 4 ≤ i by omega)
    have := Nat.le_mul_of_pos_left (10^i) hw'
    have : V*(p+1)≤100*100 := Nat.mul_le_mul hv.le hl
    omega
  have hd : p=10^i*w/V := by
    rw [eq_comm,Nat.div_eq_iff hV,mul_comm (10^i) w]
    rw [mul_add V p,mul_one] at h₂
    exact ⟨by rw [mul_comm];exact h₁.le,by rw [mul_comm p V];omega⟩
  interval_cases i
  · exact Or.inl hd
  · exact Or.inr hd

private def screen (V p : ℕ) : Bool :=
  if p.Prime then
    decide (10^31 ≡ 10 [MOD p]) && (List.range 30).all (fun r =>
      decide (¬ (10^(r+1)+10*V ≡ 1 [MOD p] ∧ (31 ∣ V → 10^(r+1) ≡ 1 [MOD 31]))))
  else true

private theorem checked : rows.all (fun y =>
    screen y.1 (100*y.2.1/y.1) && screen y.1 (1000*y.2.1/y.1)) := by decide +kernel

private theorem cycle (hh : 0<h) (he : 10^31 ≡ 10 [MOD p]) :
    10^h ≡ 10^((h-1)%30+1) [MOD p] := by
  let r := (h-1)%30
  have ht (u : ℕ) : 10^(r+1+30*u) ≡ 10^(r+1) [MOD p] := by
    induction u with
    | zero => rw [mul_zero,add_zero]
    | succ u ih =>
      have hh' := he.mul_left (10^(r+30*u))
      rw [← pow_add,← pow_succ,show r+30*u+1=r+1+30*u by omega,
        show r+30*u+31=r+1+30*(u+1) by omega] at hh'
      exact hh'.trans ih
  have hi : r+1+30*((h-1)/30)=h := by unfold r;omega
  have he' := ht ((h-1)/30)
  rw [hi] at he'
  exact he'

theorem Data.all_large (H : Data m h V w k t) : ∀ z ∈ m.primeFactors, 100≤z := by
  obtain ⟨p,hp,hmin,x,S,hs,ha⟩ := first_block H.hm
  suffices 100≤p from fun z hz => this.trans (hmin _ hz)
  by_contra! hlt
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hv := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked _ H.row)
  have hc : screen V p=true := by
    rcases small_head H hp' hlt hs ha with h'|h'
    · rw [h'];exact hv.1
    · rw [h'];exact hv.2
  rw [screen,if_pos hp',Bool.and_eq_true_iff,decide_eq_true_eq] at hc
  have hh := of_decide_eq_true (List.all_eq_true.mp hc.2 ((h-1)%30)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
  have hm := H.hm
  have hb := H.hb
  have he := H.hV
  have hu : 10^h+10*V=m*V+1 := by
    rw [← he,add_right_comm,← add_mul,Nat.sub_add_cancel (by omega)]
  apply hh
  constructor
  · have ht := (cycle H.hh hc.1).symm.add_right (10*V)
    rw [hu] at ht
    exact ht.trans ((Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) V)).add_right 1)
  intro h₁
  have ht := (cycle H.hh (by decide : 10^31 ≡ 10 [MOD 31])).symm
  rw [← he] at ht
  exact ht.trans ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h₁ (m-10))).add_right 1)

end DecimalFixedPoint.ShortPeriod
