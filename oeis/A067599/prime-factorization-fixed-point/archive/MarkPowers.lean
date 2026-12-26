import MarkCompression

/-! # An effective obstruction for sums and differences of decimal powers -/

namespace DecimalFixedPoint.Marks

open OeisA67599 Finset

variable {α : Type} {S : Finset α} {e w : α → ℕ} {c : α → ℤ} {n j : ℕ}

private theorem inactive {z : ℤ} (h : z.natAbs < 5*10^j)
    (he : z ≡ (n:ℤ) [ZMOD (10:ℤ)^(j+2)]) : atPos n j = 0 := by
  unfold atPos bit
  split
  · rename_i hx
    have ht : 0 < 10^j := by positivity
    rw [← Nat.mod_mul_right_div_self,show 10^j*100=10^(j+2) by rw [pow_add]; rfl] at hx
    have hl := (Nat.le_div_iff_mul_le ht).mp hx.1
    have hu := (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_of_le hx.2)
    let r := n%10^(j+2)
    have hh : (r:ℤ) ≡ (n:ℤ) [ZMOD (10:ℤ)^(j+2)] := by
      unfold r
      rw [Int.ModEq,Int.natCast_emod,Nat.cast_pow,Nat.cast_ofNat,Int.emod_emod]
    have hd := Int.natAbs_dvd_natAbs.mpr (Int.modEq_iff_dvd.mp (he.trans hh.symm))
    rw [Int.natAbs_pow,show (10:ℤ).natAbs=10 by rfl,pow_add 10 j 2] at hd
    change 5*10^j ≤ r at hl
    change r < 95*10^j at hu
    norm_num at hd
    have := Nat.le_of_dvd (show 0 < ((r:ℤ)-z).natAbs by omega) hd
    omega
  rfl

/-- Every set of terms ending at or before position k has small total magnitude. -/
def Light (S : Finset α) (e w : α → ℕ) (c : α → ℤ) : Prop :=
  ∀ k, (∑ i ∈ S with e i + w i ≤ k, (c i).natAbs * 10^e i) < 5*10^k

private def gapBefore (S : Finset α) (e w : α → ℕ) (i : α) : Gap :=
  ((S.filter (fun j => e j < e i)).sup fun j => e j + w j, e i - 1)

private theorem Light.small (hl : Light S e w c) (j : ℕ) :
    (∑ i ∈ S with e i + w i ≤ j, c i*(10:ℤ)^e i).natAbs < 5*10^j := by
  apply (Int.natAbs_sum_le _ _).trans_lt
  simpa only [Int.natAbs_mul,Int.natAbs_pow,show (10:ℤ).natAbs = 10 by rfl] using hl j

private theorem Light.quiet (hl : Light S e w c)
    (hn : (∑ i ∈ S, c i*(10:ℤ)^e i) = n) :
    Quiet n (S.image (gapBefore S e w)) := by
  intro g hg j hj
  obtain ⟨i,_,rfl⟩ := mem_image.mp hg
  obtain ⟨ha,hb⟩ := mem_Ico.mp hj
  change (S.filter (fun k => e k < e i)).sup (fun k => e k + w k) ≤ j at ha
  change j < e i - 1 at hb
  apply inactive (hl.small j)
  rw [Int.modEq_iff_dvd,← hn,← sum_filter_add_sum_filter_not S (fun k => e k + w k ≤ j)
    (fun k => c k*(10:ℤ)^e k), add_sub_cancel_left]
  apply dvd_sum
  intro k hk
  obtain ⟨hk,hh⟩ := mem_filter.mp hk
  have hki : e i ≤ e k := le_of_not_gt (fun h =>
    hh (Finset.sup_le_iff.mp ha k (mem_filter.mpr ⟨hk,h⟩)))
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

private theorem Light.kept_le (hl : Light S e w c)
    (hn : (∑ i ∈ S, c i*(10:ℤ)^e i) = n) :
    (kept n (S.image (gapBefore S e w))).card ≤ ∑ i ∈ S, (w i+1) := by
  let f (i : α) := Ico (e i-1) (e i+w i)
  have sub : kept n (S.image (gapBefore S e w)) ⊆ S.biUnion f := by
    intro j hj
    obtain ⟨hj,hne⟩ := mem_sdiff.mp hj
    have hh : (S.filter (fun i => j < e i+w i)).Nonempty := by
      by_contra h
      have eq : (S.filter (fun i => e i+w i ≤ j)) = S := by
        apply filter_true_of_mem
        exact fun i hi => le_of_not_gt (fun ht => h ⟨i,mem_filter.mpr ⟨hi,ht⟩⟩)
      have ht := hl.small j
      rw [eq,hn] at ht
      change n < 5*10^j at ht
      have hd : n < 10^(j+1) := by rw [pow_succ];omega
      have := (Nat.digits_length_le_iff (b:=10) (by decide) n).mpr hd
      have hj' : j < (Nat.digits 10 n).length-1 := mem_range.mp hj
      omega
    obtain ⟨i,hi,hm⟩ := exists_min_image _ e hh
    obtain ⟨hi,hj'⟩ := mem_filter.mp hi
    by_cases he : e i - 1 ≤ j
    · exact mem_biUnion.mpr ⟨i,hi,mem_Ico.mpr ⟨he,hj'⟩⟩
    exfalso
    apply hne
    refine mem_biUnion.mpr ⟨gapBefore S e w i,mem_image_of_mem _ hi,mem_Ico.mpr ⟨?_,lt_of_not_ge he⟩⟩
    apply Finset.sup_le_iff.mpr
    intro k hk
    obtain ⟨hk,hlt⟩ := mem_filter.mp hk
    exact le_of_not_gt (fun ht => (not_le.mpr hlt) (hm k (mem_filter.mpr ⟨hk,ht⟩)))
  apply ((card_le_card sub).trans card_biUnion_le).trans
  apply sum_le_sum
  intro i _
  unfold f
  rw [Nat.card_Ico]
  omega

theorem power_sum (ha : a n = n) (hn : 2 ≤ n) (hl : Light S e w c)
    (he : (∑ i ∈ S, c i*(10:ℤ)^e i) = n) :
    (Nat.digits 10 n).length ≤ (120+14*(∑ i ∈ S, (w i+1)))*2^S.card := by
  apply (compress hn ha (hl.quiet he)).trans
  exact Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hl.kept_le he)) _)
    (Nat.pow_le_pow_right (by decide) card_image_le)


/-- The exponents need not be distinct. The bound is independent of their sizes. -/
theorem signed (hn : 2 ≤ n) (ha : a n = n)
    (he : (∑ i ∈ S, c i*(10:ℤ)^e i) = n)
    (hw : ∀ i ∈ S, S.card * (c i).natAbs < 5*10^w i) :
    (Nat.digits 10 n).length ≤ (120+14*(∑ i ∈ S, (w i+1)))*2^S.card := by
  apply power_sum ha hn _ he
  intro k
  let T := S.filter (fun i => e i + w i ≤ k)
  rcases eq_empty_or_nonempty T with ht|ht
  · change (∑ i ∈ T, (c i).natAbs * 10^e i) < _
    rw [ht,sum_empty]
    positivity
  have hp := card_pos.mpr ht
  apply (Nat.mul_lt_mul_left hp).mp
  rw [mul_sum]
  have hlt (i : α) (hi : i ∈ T) :
      T.card*((c i).natAbs * 10^e i) < 5*10^k := by
    obtain ⟨hi,hk⟩ := mem_filter.mp hi
    rw [← mul_assoc]
    have hb : T.card*(c i).natAbs < 5*10^w i :=
      (Nat.mul_le_mul_right _ (card_filter_le _ _)).trans_lt (hw i hi)
    apply (Nat.mul_lt_mul_of_pos_right hb (by positivity : 0 < 10^e i)).trans_le
    rw [mul_assoc,← pow_add, add_comm (w i)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)
  have h := sum_lt_sum_of_nonempty ht hlt
  rw [sum_const,smul_eq_mul] at h
  exact h

theorem signed_width (hn : 2 ≤ n) (ha : a n = n)
    (he : (∑ i ∈ S, c i*(10:ℤ)^e i) = n) :
    (Nat.digits 10 n).length ≤
      (120+14*(∑ i ∈ S, (len S.card + len (c i).natAbs + 1)))*2^S.card := by
  apply signed (w:=fun i => len S.card + len (c i).natAbs) hn ha he
  intro i _
  have hh : S.card*(c i).natAbs < shift S.card * shift (c i).natAbs :=
    (Nat.mul_le_mul_left _ (lt_shift _).le).trans_lt
      (Nat.mul_lt_mul_of_pos_right (lt_shift _) (shift_pos _))
  rw [pow_add]
  exact hh.trans_le (Nat.le_mul_of_pos_left _ (by decide : 0 < 5))

end DecimalFixedPoint.Marks
