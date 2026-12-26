import RowBound
import CyclicShift

/-! # A small integer matrix for a common divisor of a sparse sum and 10^h−1 -/

namespace DecimalFixedPoint.Sparse

open Matrix

variable {ι : Type*} [Fintype ι] {D f p h y u w z : ℕ} [NeZero D]
variable {c x t : ι → ℕ}

/-- Add the contributions of all terms pointing to the same column. -/
def table (D h y u : ℕ) (c x t : ι → ℕ) [NeZero D] : Matrix (Fin D) (Fin D) ℤ :=
  Matrix.of fun j k => ((∑ i, if turn (t i) j=k then
    c i*10^(cost h (x i) (t i) y u j) else 0 : ℕ) : ℤ)

theorem table_size [Nonempty ι] (ha : ∀ i, D*y+t i*h ≤ D*x i+u*h)
    (hb : ∀ i, D*x i+z*h ≤ D*w+t i*h) :
    (table D h y u c x t).det.natAbs ≤ (∑ i,c i)^D*10^(D*w+u*h-(D*y+z*h)) := by
  let R (j : Fin D) := (∑ i,c i)*10^(cost h w z y u j)
  by_cases hh : D*y+z*h ≤ D*w+u*h
  · have he := sum_cost hh
    have hR : ∏ j, R j=(∑ i,c i)^D*10^(D*w+u*h-(D*y+z*h)) := by
      unfold R
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum,show D*w+u*h-(D*y+z*h)=∑ j : Fin D,cost h w z y u j by omega]
    rw [← hR]
    apply row_bound
    intro j
    simp only [table,of_apply,Int.natAbs_natCast]
    rw [Finset.sum_comm]
    unfold R
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (cost_le (ha i) (hb i) j))
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  have := ha i
  have := hb i
  omega

theorem table_ne (hp : p.Prime) (hp' : ¬p ∣ 10)
    (o : ι) (ho : t o=0) (hc : ¬p ∣ c o) (hc' : ∀ i, i≠o → p ∣ c i) :
    (table D h y u c x t).det≠0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : (10:ZMod p)≠0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 10 p).mp hp'
  have hz : (c o:ZMod p)≠0 := mt (ZMod.natCast_eq_zero_iff (c o) p).mp hc
  apply diagonal_ne hp (fun j => (c o : ZMod p)*10^(cost h (x o) (t o) y u j))
    (fun j => mul_ne_zero hz (pow_ne_zero _ hn))
  ext j k
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,table,of_apply,Int.coe_castRingHom,
    Int.cast_natCast]
  rw [Nat.cast_sum,diagonal_apply]
  rw [Finset.sum_eq_single o]
  · by_cases hj : j=k <;> simp [ho,hj]
  · intro i _ hi
    have hci := (ZMod.natCast_eq_zero_iff (c i) p).mpr (hc' i hi)
    by_cases hj : turn (t i) j=k <;> simp [hj,hci]
  · simp

private theorem scale_cancel (hf : f ∣ 10^h-1) (hh : 0<h) (a : ZMod f)
    (he : 10^y*a=0) : a=0 := by
  have hp := (Nat.modEq_iff_dvd' (Nat.one_le_pow h 10 (by decide))).mpr hf
  have hp' : (10:ZMod f)^h=1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hp.symm
  have hw := congrArg (fun b : ZMod f => 10^(h*y-y)*b) he
  simp only [← mul_assoc,← pow_add,Nat.sub_add_cancel (Nat.le_mul_of_pos_left y hh),
    pow_mul,hp',one_pow,one_mul,mul_zero] at hw
  exact hw

theorem table_dvd (hf : f ∣ 10^h-1) (hh : 0<h)
    (hc : f ∣ ∑ i,c i*10^(x i)) (ha : ∀ i, D*y+t i*h ≤ D*x i+u*h) :
    f ∣ (table D h y u c x t).det.natAbs := by
  let v : Fin D → ZMod f := fun j => 10^(level h 0 j)
  apply kernel_dvd v 0 (by simp [v,level])
  funext j
  change (∑ k : Fin D, ((table D h y u c x t j k : ℤ) : ZMod f)*v k)=0
  simp only [table,of_apply,Int.cast_natCast]
  simp only [Nat.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply scale_cancel (y:=y) hf hh
  rw [Finset.mul_sum]
  have hc' := (ZMod.natCast_eq_zero_iff _ f).mpr hc
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hc'
  have hs := congrArg (fun g : ZMod f => g*10^(level h u j)) hc'
  simp only [Finset.sum_mul,zero_mul] at hs
  refine (Finset.sum_congr rfl ?_).trans hs
  intro i _
  rw [Finset.sum_eq_single (turn (t i) j)]
  · simp only [if_true,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,v,periodic_level hf]
    calc
      _ = (c i:ZMod f)*10^(cost h (x i) (t i) y u j + (y+level h (t i) j)) := by
        rw [pow_add,pow_add];ring
      _ = _ := by rw [cost_eq (ha i),pow_add,mul_assoc]
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

end DecimalFixedPoint.Sparse

namespace DecimalFixedPoint.Sparse

variable {ι : Type*} [Fintype ι] {D f p h S L J : ℕ}
variable {c x t : ι → ℕ}

/-- A rotation of weight D and error spread S is impossible when the divisor
has more decimal places than the weight of that rotation. -/
theorem rotation_bound (hD : 0<D) (hf : f ∣ 10^h-1) (hh : 0<h)
    (hc : f ∣ ∑ i,c i*10^(x i))
    (hp : p.Prime) (hp' : ¬p ∣ 10) (o : ι) (ho : t o=0)
    (hn : ¬p ∣ c o) (hz : ∀ i, i≠o → p ∣ c i)
    (ha : ∀ i j, D*x i+t j*h ≤ D*x j+t i*h+S)
    (hl : ∑ i,c i < 10^L) (hj : 10^J≤f) :
    J<D*L+S := by
  have : NeZero D := ⟨hD.ne'⟩
  have : Nonempty ι := ⟨o⟩
  let g (i : ι) := (↑(D*x i) : ℤ) - ↑(t i*h)
  obtain ⟨l,_,hmin⟩ := Finset.exists_min_image Finset.univ g (Finset.univ_nonempty)
  obtain ⟨r,_,hmax⟩ := Finset.exists_max_image Finset.univ g (Finset.univ_nonempty)
  have h₁ (i : ι) : D*x l+t i*h ≤ D*x i+t l*h := by
    have hh := hmin i (Finset.mem_univ _)
    unfold g at hh
    omega
  have h₂ (i : ι) : D*x i+t r*h ≤ D*x r+t i*h := by
    have hh := hmax i (Finset.mem_univ _)
    unfold g at hh
    omega
  have hd := table_dvd hf hh hc h₁
  have hne := table_ne (D:=D) (x:=x) (h:=h) (y:=x l) (u:=t l) hp hp' o ho hn hz
  have hle := (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hd).trans (table_size h₁ h₂)
  have hdiff : D*x r+t l*h-(D*x l+t r*h)≤S := by have := ha r l;omega
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<10)).mp
  apply (hj.trans hle).trans_lt
  rw [pow_add,mul_comm D L,pow_mul]
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.pow_lt_pow_left hl hD.ne')
    (Nat.pow_le_pow_right (by decide) hdiff) (by positivity)

end DecimalFixedPoint.Sparse
