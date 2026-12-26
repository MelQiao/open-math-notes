import PeriodLift

/-! # The decimal cut determined by a common divisor of B and 10^h - 1 -/

namespace DecimalFixedPoint.Progression

open OeisA67599

variable {m d h f u V j w p : ℕ}

private theorem cut {A : ℕ} (hj : 0 < j) (hh : j ≤ h) (hf : 0 < f)
    (hb : 10*A < u*f) (hw : A*10^j+1=f*w) (hv : f*V+1=10^h) :
    ∃ k, 0 < k ∧ 10*k ≤ V+u ∧ A+10^(h-j)=k*f ∧
      V*A+k+V*10^(h-j)=k*10^h := by
  have hl := Nat.pow_le_pow_right (by decide : 0<10) (show 1≤j by omega)
  have h₁ : 10*w≤u*10^j := by
    apply Nat.le_of_mul_le_mul_left _ hf
    have hh := Nat.mul_le_mul_right (10^j) (show 10*A+1 ≤ u*f by omega)
    rw [add_mul,one_mul,mul_assoc] at hh
    rw [mul_left_comm,← hw,mul_add,← mul_assoc f,mul_comm f]
    omega
  have he : 10^h=10^j*10^(h-j) := by rw [← pow_add,Nat.add_sub_of_le hh]
  have hd : 10^j ∣ V+w := by
    have ht : V*w*f+w=V*A*10^j+(V+w) := by linear_combination V*hw.symm
    have ht' : V*w*f+w=(10^j*10^(h-j))*w := by
      rw [← he]
      linear_combination w*hv
    rw [ht] at ht'
    apply (Nat.dvd_add_iff_right (dvd_mul_left (10^j) (V*A))).mpr
    rw [ht']
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨k,hk⟩ := hd
  have hk₀ : 0 < k := by
    by_contra! h
    rw [show k=0 by omega,mul_zero] at hk
    have : f*w=0 := by rw [show w=0 by omega,mul_zero]
    omega
  have hk' : 10*k ≤ V+u := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 10^j)
    have hv' := Nat.mul_le_mul_right V hl
    rw [mul_left_comm,← hk,mul_add (10^j),mul_comm (10^j) u]
    omega
  have ha : A+10^(h-j)=k*f := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<10^j)
    rw [mul_add,← he]
    linear_combination hw - hv + f*hk
  refine ⟨k,hk₀,hk',ha,?_⟩
  linear_combination V*ha + k*hv

theorem period_cut (hd : fits m d) (hb : 10*a m < m-10)
    (hh : 0 < h) (hu : m-10=u*f) (hv : f*V+1=10^h) :
    ∃ j k, 1 ≤ j ∧ j ≤ h ∧ 0 < k ∧ 10*k ≤ V+u ∧ a m+10^(h-j)=k*f ∧
      V*a m+k+V*10^(h-j)=k*10^h ∧ V*m+u=u*10^h+10*V := by
  have hf : f∣m-10 := by rw [hu]; exact dvd_mul_left _ _
  have hf' : 0 < f := Nat.pos_of_dvd_of_pos hf (by omega)
  obtain ⟨w,hw⟩ := short hd hf (show f ∣ 10^h-1 from ⟨V,by omega⟩)
  rw [hu] at hb
  have hl := Nat.mod_lt d hh
  obtain ⟨k,hk,hk',ha,ha'⟩ := cut (by omega) (by omega) hf' hb hw hv
  refine ⟨d%h+1,k,by omega,by omega,hk,hk',ha,ha',?_⟩
  have hb' : m=u*f+10 := by omega
  linear_combination V*hb' + u*hv

theorem suffix_digits (l : List ℕ) (z : ℕ) :
    ∃ x S, S < 10^x ∧ l.foldl concatenateNats z=z*10^x+S := by
  induction l generalizing z with
  | nil => exact ⟨0,0,by decide,by simp⟩
  | cons y l ih =>
    obtain ⟨x,S,hS,he⟩ := ih (concatenateNats z y)
    refine ⟨(Nat.digits 10 y).length+x,y*10^x+S,?_,?_⟩
    · rw [pow_add]
      have hh := Nat.mul_le_mul_right (10^x) (show y+1 ≤ shift y from lt_shift y)
      rw [add_mul,one_mul,shift] at hh
      omega
    rw [List.foldl_cons,he,concatenateNats,pow_add]
    ring

theorem entry_position (hm : 2 ≤ m) (hmem : p ∈ m.primeFactorsList.dedup.flatMap
    (fun q => [q,m.primeFactorsList.count q])) :
    ∃ P x S, S < 10^x ∧ a m=(P*shift p+p)*10^x+S := by
  obtain ⟨l,r,he⟩ := List.append_of_mem hmem
  refine ⟨l.foldl concatenateNats 0,?_⟩
  simp only [a,if_neg (not_lt.mpr hm),he,List.foldl_append,List.foldl_cons]
  exact suffix_digits r _

theorem prime_position (hm : 2 ≤ m) (hp : p ∈ m.primeFactors) :
    ∃ P x S, S < 10^x ∧ a m=(P*shift p+p)*10^x+S := by
  exact entry_position hm (List.mem_flatMap.mpr ⟨p,List.mem_dedup.mpr
    (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp),List.mem_cons_self⟩)

end DecimalFixedPoint.Progression
