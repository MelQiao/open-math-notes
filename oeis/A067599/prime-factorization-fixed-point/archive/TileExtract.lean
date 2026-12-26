import CutPosition

/-! # Extracting the digits of an entry in the factorization of a periodic number -/

namespace DecimalFixedPoint.Tiles

open OeisA67599 Progression

variable {n p z V W h : ℕ}

def Entry (n z : ℕ) : Prop :=
  z ∈ n.primeFactorsList.dedup.flatMap (fun p => [p,n.primeFactorsList.count p])

theorem prime_entry (hp : p ∈ n.primeFactors) : Entry n p := by
  exact List.mem_flatMap.mpr ⟨p,List.mem_dedup.mpr
    (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp),List.mem_cons_self⟩

theorem one_entry (hp : p ∈ n.primeFactors) (he : n.factorization p=1) : Entry n 1 := by
  exact List.mem_flatMap.mpr ⟨p,List.mem_dedup.mpr
    (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp),by
      simp only [Nat.primeFactorsList_count_eq,he,List.mem_cons,List.not_mem_nil]
      exact Or.inr (Or.inl trivial)⟩

theorem read_entry (hn : 2 ≤ n) (ha : a n=n) (hz : 0<z) (hm : Entry n z)
    (hl : n < 10^h) (hw : 0<W) (hw' : W≤V) (hd : 10^h ∣ V*n+W) :
    ∃ c x, 0<c ∧ c≤V ∧ c*10^x ≡ W [MOD V] ∧ shift z ∣ V*z+c := by
  obtain ⟨M,x,S,hS,hA⟩ := entry_position hn hm
  rw [ha] at hA
  have hs : z*10^x ≤ n :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left z (M*shift z))).trans (by omega)
  have hi : shift z*10^x ∣ 10^h := by
    have ht := (Nat.mul_le_mul_right (10^x) (shift_le hz)).trans_lt
      (by rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left (hs.trans_lt hl) (by decide))
    rw [shift,← pow_add,mul_comm 10 (10^h),← pow_succ] at ht
    rw [shift,← pow_add]
    exact pow_dvd_pow _ (Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<10)).mp ht))
  obtain ⟨a,c,_,hc,_,hcx,he⟩ := extract (E:=0) hA hS hw (by simpa using hi.trans hd)
  refine ⟨c,x,hc,?_,?_,⟨a,by rw [mul_comm _ a]; omega⟩⟩
  · apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<10^x)
    have ht := Nat.mul_le_mul_left V hS
    rw [Nat.mul_succ] at ht
    omega
  rw [hcx]
  exact Nat.ModEq.modulus_mul_add

theorem ninth (x : ℕ) : 10^x ≡ 1 [MOD 9] := by
  simpa only [one_pow] using (show 10 ≡ 1 [MOD 9] by decide).pow x

theorem ones_entry (hn : 2 ≤ n) (ha : a n=n) (hz : 0<z) (hm : Entry n z)
    (he : 9*n+1=10^h) : 9*z+1=shift z := by
  obtain ⟨c,x,_,hc,he',hd⟩ := read_entry hn ha hz hm (V:=9) (W:=1)
    (show n<10^h by omega) (by decide) (by decide) (by rw [he])
  have hec : c=1 := by
    have h : c ≡ 1 [MOD 9] := (by simpa using (ninth x).mul_left c :
      c*10^x ≡ c [MOD 9]).symm.trans he'
    unfold Nat.ModEq at h
    omega
  subst c
  obtain ⟨a,he⟩ := hd
  have ha' : a<9 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=shift z)
    rw [← he]
    have := lt_shift z
    omega
  have h : a ≡ 1 [MOD 9] := by
    have hh := (ninth (Nat.digits 10 z).length).mul_right a
    rw [one_mul,← shift,← he] at hh
    exact hh.symm.trans Nat.ModEq.modulus_mul_add
  rw [he,h.eq_of_lt_of_lt ha' (by decide),mul_one]

end DecimalFixedPoint.Tiles
