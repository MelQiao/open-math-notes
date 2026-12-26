import Crowded

/-!
# Decoding a short prefix with small primes

The prime powers through the crossing determine an integer M, and
a(M) is their encoding. The suffix width and M suffice to recover n.
-/

namespace DecimalFixedPoint.Counting

open OeisA67599 Tail DecimalFixedPoint.Odd

variable {D n t : ℕ} {s r : List ℕ}

def choices (D B : ℕ) : ℕ → Finset ℕ
  | 0 => {1}
  | t+1 =>
    (((Finset.range B ×ˢ Finset.range (8*D+1)) ×ˢ choices D B t).image
      fun ((q,e),m) => q^e*m)

theorem choices_bound (D B t : ℕ) : (choices D B t).card ≤ (B*(8*D+1))^t := by
  induction t with
  | zero => simp [choices]
  | succ t ih =>
    rw [choices,pow_succ' _ t]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product,Finset.card_product,Finset.card_range,Finset.card_range]
    exact Nat.mul_le_mul_left _ ih

private theorem represented {B : ℕ} (hB : 1 < B) (hn : 2 ≤ n) (hD : n < 10^(2*D)) (hs : s.length ≤ t)
    (hp : ∀ q ∈ s, q ∈ n.primeFactors ∧ q < B) : value n s ∈ choices D B t := by
  induction t generalizing s with
  | zero =>
    obtain rfl : s = [] := by simpa using hs
    simp [value,choices]
  | succ t ih =>
    rw [choices]
    rw [Finset.mem_image]
    cases s with
    | nil =>
      exact ⟨((1,0),value n []),Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hB, Finset.mem_range.mpr (Nat.succ_pos _)⟩,
        ih (s := []) (Nat.zero_le t) (by simp)⟩,by simp [value]⟩
    | cons p s =>
      obtain ⟨hm,hp'⟩ := hp p (List.mem_cons_self ..)
      have he : n.factorization p < 8*D := by
        have hu := Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hm).two_le (n.factorization p)
        have hv := Nat.le_of_dvd (by omega : 0 < n) (Nat.ordProj_dvd n p)
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
          (((hu.trans hv).trans_lt hD).trans_le (bit_bound D))
      exact ⟨((p,n.factorization p),value n s),Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hp',Finset.mem_range.mpr (Nat.lt_succ_of_lt he)⟩,
        ih (s := s) (Nat.le_of_succ_le_succ hs) (fun q hq => hp _ (List.mem_cons_of_mem p hq))⟩,rfl⟩

def shortValues (D t : ℕ) : Finset ℕ :=
  (choices D (10^23) t ×ˢ Finset.range (2*D+1)).image fun (m,j) =>
    ((a m+1)*10^j-1)/m*m

theorem short_bound (D t : ℕ) :
    (shortValues D t).card ≤ (10^23*(8*D+1))^t * (2*D+1) := by
  unfold shortValues
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product,Finset.card_range]
  exact Nat.mul_le_mul_right _ (choices_bound D (10^23) t)

theorem short_of_crossing (hn : 2 ≤ n) (ha : a n = n) (hD : n < 10^(2*D))
    (c : Crossing D n) (hs : n.primeFactorsList.dedup = s ++ c.p :: r)
    (hM : c.M = value n s) (he : c.e = n.factorization c.p)
    (hb : c.b = (Nat.digits 10 c.p).length) (hR : c.R = space n r)
    (ht : s.length < t) (hp : c.p < 10^23) :
    n ∈ shortValues D t := by
  obtain ⟨ho,hm,_⟩ := factor_data hn ha hD
  have hs' : n.primeFactorsList.dedup = (s++[c.p])++r := by rw [hs,List.append_assoc];rfl
  rw [hs',List.pairwise_append] at ho
  rw [hs'] at hm
  have hsub (q : ℕ) (hq : q ∈ s++[c.p]) : q ∈ n.primeFactors :=
    hm _ (List.mem_append_left _ hq)
  have hlt (q : ℕ) (hq : q ∈ s++[c.p]) : q ∈ n.primeFactors ∧ q < 10^23 := by
    refine ⟨hsub q hq,?_⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact ((List.pairwise_append.mp ho.1).2.2 q hq c.p (List.mem_singleton_self _)).trans hp
    · rwa [List.mem_singleton.mp hq]
  obtain ⟨j,hj⟩ := pure_scale n r
  rw [← hR] at hj
  have hj' : j ≤ 2*D := by
    have hh := Nat.le_mul_of_pos_left c.R (shift_pos c.e)
    rw [← c.remaining,hj] at hh
    exact ((Nat.pow_le_pow_iff_right (by decide : 1 < 10)).mp hh).trans
      ((Nat.sub_le _ _).trans c.width_le)
  have hx : value n (s++[c.p]) = c.M*c.p^c.e := by simp [hM,he,value]
  have hc : a (c.M*c.p^c.e) = partialCode c.M c.b c.p c.e := by
    rw [← hx, prefix_code hn ho.1 hsub, partialCode, hM, hb, he,
      prefix_code hn (List.pairwise_append.mp ho.1).1
        (fun q hq => hsub q (List.mem_append_left _ hq))]
    simp only [code,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.foldl_append,
      List.foldl_cons,List.foldl_nil,concatenateNats,shift,List.append_nil]
  have ht' := represented (t := t) (by decide : 1 < (10:ℕ)^23) hn hD (s := s++[c.p]) (by simpa using ht) hlt
  rw [hx] at ht'
  refine Finset.mem_image.mpr ⟨(c.M*c.p^c.e,j),Finset.mem_product.mpr
    ⟨ht',Finset.mem_range.mpr (Nat.lt_succ_of_le hj')⟩,?_⟩
  simp only [hc,← hj]
  exact recover_small c.div c.after c.lower c.upper

end DecimalFixedPoint.Counting
