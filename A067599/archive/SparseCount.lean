import LastTwo
import DivisorEstimate
import Mathlib.Data.Finset.Prod

/-!
# Fixed points with at most one, two or three singleton primes

The last two singleton primes are recovered from one divisor of the
completed product. This costs a subpolynomial factor. With at most three
singletons, the one remaining singleton costs at most a cube root.
-/

namespace DecimalFixedPoint

open OeisA67599

/-- Count original fixed points having at most s prime divisors of multiplicity one. -/
def sparseCount (X s : ℕ) : ℕ :=
  ((Finset.range X).filter (fun n => 2 ≤ n ∧ a n = n ∧ few n 2 ≤ s)).card

namespace Sparse

variable {B n m r q D X H Y k s : ℕ}

@[irreducible] private def one (B D : ℕ) : Finset ℕ :=
  (Finset.range B ×ˢ Finset.range (D+1)).image fun w =>
    w.1 * ((10*a w.1*10^w.2+1)/(w.1-10))

private theorem one_card (B D : ℕ) : (one B D).card ≤ B*(D+1) := by
  unfold one
  apply Finset.card_image_le.trans_eq
  rw [Finset.card_product,Finset.card_range,Finset.card_range]

private theorem one_mem (hd : m*q < 10^D) (hm : 2 ≤ m) (hb : m < B)
    (he : (m-10)*q = 10*a m*shift q+1) : m*q ∈ one B D := by
  have hq : q < 10^D := (Nat.le_mul_of_pos_left q (by omega : 0 < m)).trans_lt hd
  have ht := (Nat.digits_length_le_iff (b := 10) (k := D) (by decide) q).mpr hq
  have hp : 0 < m-10 := Nat.pos_of_mul_pos_right (by omega : 0 < (m-10)*q)
  unfold one
  refine Finset.mem_image.mpr ⟨(m,(Nat.digits 10 q).length),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hb,Finset.mem_range.mpr (Nat.lt_succ_of_le ht)⟩,?_⟩
  change m*((10*a m*shift q+1)/(m-10)) = m*q
  rw [← he,Nat.mul_div_cancel_left _ hp]

private def byDivisor (X : ℕ) (w : ℕ × ℕ × ℕ) : Finset ℕ :=
  let T := Triple.target w.1 (10^w.2.1) (10^w.2.2)
  if T ≤ X^2 then
    T.divisors.image (fun x => (x+10)*((T/x+100*10^w.2.2)/w.1))
  else ∅

private def two (B D X : ℕ) : Finset ℕ :=
  (Finset.range B ×ˢ Finset.range (D+1) ×ˢ Finset.range (D+1)).biUnion (byDivisor X)

private theorem two_card (B D : ℕ) (hk : 0 < k) (hX : X ≤ Y^k) :
    (two B D X).card ≤ B*(D+1)^2*(k^(2^k)*Y^2) := by
  apply (Finset.card_biUnion_le_card_mul _ _ (k^(2^k)*Y^2) ?_).trans_eq
  · rw [Finset.card_product,Finset.card_product,Finset.card_range,Finset.card_range,pow_two (D+1)]
  intro w _
  unfold byDivisor
  dsimp only
  split
  · rename_i ht
    exact Finset.card_image_le.trans (divisors_le hk ht hX)
  · simp

private theorem two_mem (hx : m*r*q < X) (hd : X ≤ 10^D) (hm : 2 ≤ m) (hb : m < B)
    (hr : r.Prime) (hq : q.Prime) (hlt : r < q)
    (he : (m*r-10)*(m*q-100*shift q) = Triple.target m (shift r) (shift q)) :
    m*r*q ∈ two B D X := by
  have hm' : 0 < m := by omega
  have hmr := Nat.mul_pos hm' hr.pos
  have h₀ := (Nat.le_mul_of_pos_left q hmr).trans_lt (hx.trans_le hd)
  have h₁ := (Nat.digits_length_le_iff (b := 10) (k := D) (by decide) r).mpr (hlt.trans h₀)
  have h₂ := (Nat.digits_length_le_iff (b := 10) (k := D) (by decide) q).mpr h₀
  have hmX := ((Nat.le_mul_of_pos_right m hr.pos).trans
    (Nat.le_mul_of_pos_right _ hq.pos)).trans hx.le
  let T := Triple.target m (shift r) (shift q)
  have ht : T ≤ X^2 := by
    calc
      _ = (m*r-10)*(m*q-100*shift q) := he.symm
      _ ≤ m*r*(m*q) := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      _ = m*(m*r*q) := by ring
      _ ≤ X^2 := by rw [pow_two];exact Nat.mul_le_mul hmX hx.le
  have ht' : 0 < T := by
    have := shift_pos q
    unfold T Triple.target
    positivity
  have hp : 0 < (m*r-10)*(m*q-100*shift q) := he.symm ▸ ht'
  have hv := Nat.pos_of_mul_pos_right hp
  have hu := Nat.pos_of_mul_pos_left hp
  refine Finset.mem_biUnion.mpr ⟨(m,(Nat.digits 10 r).length,(Nat.digits 10 q).length),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hb,Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h₁),Finset.mem_range.mpr (Nat.lt_succ_of_le h₂)⟩⟩,?_⟩
  change m*r*q ∈ if T ≤ X^2 then T.divisors.image
    (fun x => (x+10)*((T/x+100*shift q)/m)) else ∅
  rw [if_pos ht]
  have hx' : m*r-10 ∣ T := ⟨_,he.symm⟩
  refine Finset.mem_image.mpr ⟨m*r-10,Nat.mem_divisors.mpr ⟨hx',ht'.ne'⟩,?_⟩
  dsimp only [T]
  rw [← he,Nat.mul_div_cancel_left _ hv,Nat.sub_add_cancel (by omega : 10 ≤ m*r),
    Nat.sub_add_cancel (by omega : 100*shift q ≤ m*q),Nat.mul_div_cancel_left _ hm']

theorem estimate (hs : s ≤ 3) (hc : s = 3 → X ≤ H^3) (hH : 0 < H)
    (hd : X ≤ 10^D) (hk : 0 < k) (hX : X ≤ Y^k) :
    sparseCount X s ≤ 10^201 + 10^201*(D+1) + 10^156*H*(D+1)^2*(k^(2^k)*Y^2) := by
  let A := Finset.range (10^201) ∪ one (10^201) D
  have ha : A.card ≤ 10^201 + 10^201*(D+1) := by
    apply (Finset.card_union_le _ _).trans
    rw [Finset.card_range]
    exact Nat.add_le_add_left (one_card _ _) _
  have hh : (Finset.range X).filter (fun n => 2 ≤ n ∧ a n = n ∧ few n 2 ≤ s) ⊆
      A ∪ two (10^156*H) D X := by
    intro n hn
    unfold A
    rw [Finset.mem_union,Finset.mem_union]
    obtain ⟨h,h₂,hf,h₃⟩ := Finset.mem_filter.mp hn
    have hx := Finset.mem_range.mp h
    rcases split h₂ hf (h₃.trans hs) hH (fun h => hx.le.trans (hc (by omega))) with
      h | ⟨m,q,rfl,hm,hb,_,he⟩ | ⟨m,r,q,rfl,hm,hb,hr,hq,hlt,he⟩
    · exact Or.inl (Or.inl (Finset.mem_range.mpr h))
    · have hmem := one_mem (hx.trans_le hd) hm hb he
      exact Or.inl (Or.inr hmem)
    · exact Or.inr (two_mem hx hd hm hb hr hq hlt he)
  exact (Finset.card_le_card hh).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ha (two_card _ _ hk hX)))

theorem singleton_bound (hd : X ≤ 10^D) :
    sparseCount X 1 ≤ 10^142 + 10^111*(D+1) := by
  have hh : (Finset.range X).filter (fun n => 2 ≤ n ∧ a n = n ∧ few n 2 ≤ 1) ⊆
      Finset.range (10^142) ∪ one (10^111) D := by
    intro n hn
    rw [Finset.mem_union]
    obtain ⟨h,h₂,hf,h₃⟩ := Finset.mem_filter.mp hn
    have hx := (Finset.mem_range.mp h).trans_le hd
    rcases small_or_powerful_prefix h₂ hf h₃ with h | ⟨m,q,rfl,_,hm,hb,_,_,_,_,_,he⟩
    · exact Or.inl (Finset.mem_range.mpr h)
    · have hmem := one_mem hx hm hb he
      exact Or.inr hmem
  apply (Finset.card_le_card hh).trans
  apply (Finset.card_union_le _ _).trans
  rw [Finset.card_range]
  exact Nat.add_le_add_left (one_card _ _) _

end Sparse

end DecimalFixedPoint
