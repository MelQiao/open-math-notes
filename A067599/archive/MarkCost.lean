import MarkGaps
import MarkedLength

/-! # A long quiet interval has no effect on shorter truncations -/

namespace DecimalFixedPoint.Marks

open OeisA67599 Length Finset

variable {n p q i k : ℕ} {u : ℕ → ℕ} {G : Finset Gap}

private theorem stable_range (hi : i ≤ k)
    (he : ∀ j, i ≤ j → j < k → atPos p j = 0) : trunc p k = trunc p i := by
  induction k with
  | zero => rw [show i = 0 by omega]
  | succ k ih =>
    by_cases h : i ≤ k
    · exact (trunc_stable (he _ h (by omega))).trans (ih h (by
        intro j hj ht
        exact he j hj (by omega)))
    rw [show i=k+1 by omega]

private theorem within (hp : p ∈ once n) (k : ℕ) : places p k ≤ len p := by
  rcases lt_or_ge k (len p) with h|h
  · exact (places_le p hp k).trans h
  have ht : p < 10^k := (lt_shift p).trans_le (Nat.pow_le_pow_right (by decide) h)
  unfold places
  rw [trunc_done ht]
  exact le_rfl

theorem Layout.short (h : Layout n (once n) u) (hc : Quiet n G) (k : ℕ) :
    ∑ p ∈ once n, places p k ≤ (once n).card + ((kept n G).card +
      ∑ g ∈ G with cost (once n) u g < k, cost (once n) u g) := by
  apply h.cover (w := fun p => places p k) (fun _ hp => within hp k)
  intro g hg j hj hgj
  obtain ⟨p,hp,hj⟩ := mem_biUnion.mp hj
  obtain ⟨hl,hu⟩ := mem_Ico.mp hj
  change j < u p + places p k at hu
  have hw := within hp k
  obtain ⟨h₁,h₂⟩ := h.piece_le hc hg hp (j:=j) (mem_Ico.mpr (by omega)) hgj
  obtain ⟨h₃,_⟩ := mem_Ico.mp hgj
  let i := j - (u p + 1)
  have hi : i+1 < places p k := by unfold i;omega
  have hv := places_le p hp k
  by_contra! hge
  have he : trunc p k = trunc p i := by
    apply stable_range (by omega)
    intro a ha hak
    rw [← h.read p hp a (by omega)]
    exact hc g hg _ (mem_Ico.mpr (by unfold i at ha;omega))
  have ht : places p k = places p i := by unfold places;rw [he]
  have := places_le p hp i
  omega

theorem Layout.all_costs (h : Layout n (once n) u) :
    ∑ p ∈ once n, len p ≤ (once n).card + ((kept n G).card +
      ∑ g ∈ G, cost (once n) u g) := by
  let t := ∑ g ∈ G, cost (once n) u g
  have ht (g : Gap) (hg : g ∈ G) : cost (once n) u g < t+1 :=
    Nat.lt_succ_of_le (single_le_sum (f:=cost (once n) u) (fun _ _ => Nat.zero_le _) hg)
  have hh := h.cover (w:=len) (fun _ _ => le_rfl) (k:=t+1) (G:=G)
    (fun g hg _ _ _ => ht g hg)
  rwa [filter_true_of_mem ht] at hh

theorem Layout.ceiling (h : Layout n (once n) u) (hc : Quiet n G)
    (hmax : ∀ p ∈ n.primeFactors, p ≤ q) (g : Gap) (hg : g ∈ G) :
    cost (once n) u g ≤ len q := by
  by_cases he : (piece (once n) u g).Nonempty
  · obtain ⟨j,hj⟩ := he
    obtain ⟨hj,hj'⟩ := mem_inter.mp hj
    obtain ⟨p,hp,hj⟩ := mem_biUnion.mp hj
    have ht := (h.piece_le hc hg hp hj hj').1
    have hl : len p ≤ len q := (Nat.digits_length_le_iff (b := 10) (by decide) p).mpr
      ((hmax p (mem_filter.mp hp).1).trans_lt (lt_shift q))
    omega
  rw [cost,not_nonempty_iff_eq_empty.mp he,card_empty]
  omega

/-- At the largest cost, every other cost is already available to pay for it. -/
theorem sorted_costs {α : Type} [DecidableEq α] (S : Finset α) (c : α → ℕ) (B : ℕ)
    (hc : ∀ g ∈ S, c g ≤ B + ∑ j ∈ S with c j < c g, c j) :
    B + ∑ g ∈ S, c g ≤ B*2^S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases eq_empty_or_nonempty S with h|h
    · simp [h]
    obtain ⟨a,ha,hm⟩ := S.exists_max_image c h
    have sub (g : α) (hg : g ∈ S) : (S.filter fun i => c i < c g) ⊆ S.erase a := by
      intro i hi
      obtain ⟨hi,hlt⟩ := mem_filter.mp hi
      exact mem_erase.mpr ⟨fun e => (not_lt.mpr (hm g hg)) (e ▸ hlt),hi⟩
    have ht := ih (S.erase a) (erase_ssubset ha) (by
      intro g hg
      have hg' := mem_of_mem_erase hg
      apply (hc g hg').trans
      exact Nat.add_le_add_left (sum_le_sum_of_subset
        (fun i hi => mem_filter.mpr ⟨sub g hg' hi,(mem_filter.mp hi).2⟩)) _)
    have hb := (hc a ha).trans (Nat.add_le_add_left (sum_le_sum_of_subset (sub a ha)) B)
    rw [← card_erase_add_one ha, pow_succ, ← sum_erase_add _ _ ha]
    nlinarith

end DecimalFixedPoint.Marks
