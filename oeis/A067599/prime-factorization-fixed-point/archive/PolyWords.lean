import PolyGrowth
import BalanceWords

/-! # A separate repeated word in each prime, allowing unequal widths -/

namespace DecimalFixedPoint.PolyTail

open OeisA67599

def extra (k : ℕ) (u : List ℕ) := (u.map (fun p => (Nat.digits 10 p).length-k)).sum

variable {p r k m q A b : ℕ} {l : List Block} {u bs : List ℕ}

theorem describe (hw : List.Forall₂ Balance.Word u bs)
    (hp : ∀ p ∈ u, p.Prime ∧ k ≤ (Nat.digits 10 p).length) :
    ∃ l : List Block, ps l = u ∧ cost l = 10^bs.sum ∧ widths l = 10^extra k u ∧
      Ready (10^k) l ∧ ∀ i ∈ l, i.w = 10^((Nat.digits 10 i.p).length-k) := by
  induction hw with
  | nil => exact ⟨[],rfl,by simp [cost],by simp [widths,extra],by simp [Ready],by simp⟩
  | @cons p b u bs hw _ ih =>
    obtain ⟨hp₀,hp₁⟩ := hp p List.mem_cons_self
    obtain ⟨j,hj,hc,hf⟩ := Balance.block_of_word hp₀ rfl hw
    obtain ⟨l,hl,ht,hs,hg,hy⟩ := ih (fun y h => hp _ (List.mem_cons_of_mem _ h))
    let w := 10^((Nat.digits 10 p).length-k)
    let i : Block := ⟨j,w⟩
    have hi : i.p = p := hj
    have hw' : w*10^k = shift p := by
      unfold w shift
      rw [← pow_add,Nat.sub_add_cancel hp₁]
    have hh : Fit (10^k) i := by
      refine ⟨?_,show 0 < w by unfold w; positivity⟩
      change Balance.Fit (w*10^k) j
      rw [hw']
      exact hf
    refine ⟨i::l,by rw [ps_cons,hi,hl],?_,?_,?_,?_⟩
    · rw [cost_cons,List.sum_cons,pow_add,ht,show i.h = 10^b from hc]
    · rw [widths_cons,hs]
      simp only [extra,List.map_cons,List.sum_cons,pow_add]
      rfl
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hh
      · exact hg _ hz
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · rw [hi]
      · exact hy _ hz

def overhead (m A d : ℕ) := (Nat.digits 10 (2*(m+A+12*d+11))).length+2*d

def wordHeight (m d b e : ℕ) := (m+a m+12*d+11)*(11^d*10^b*10^e)

theorem cost_digits (m d b e : ℕ) :
    2*wordHeight m d b e ≤ 10^(overhead m (a m) d+b+e) := by
  rw [wordHeight,← mul_assoc 2,← mul_assoc,← mul_assoc,overhead,
    pow_add 10 _ e,pow_add 10 _ b,pow_add 10 _ (2*d),pow_mul]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  exact Nat.mul_le_mul (lt_shift _).le (Nat.pow_le_pow_left (by decide) _)

/-- Each described prime may have its own fixed prefix, middle word and
suffix. The last prime has no description constraint. -/
theorem words_every_D (hw : List.Forall₂ Balance.Word (p::r::u) bs)
    (ho : Ordered m ((p::r::u)++[q]))
    (hf : a (m*(p::r::u).prod*q) = m*(p::r::u).prod*q)
    (hk : (Nat.digits 10 p).length = k)
    (hb : 2*10^((Nat.digits 10 r).length-k)+2 ≤ a m) :
    k ≤ (Nat.digits 10 q).length ∧
    ∀ D : ℕ, 0 < D → 10^(k+1) ≤
      (2*wordHeight m (p::r::u).length bs.sum (extra k (p::r::u)))^(D+2)*
      10^gap k (Nat.digits 10 q).length D := by
  have hp : ∀ z ∈ p::r::u, z.Prime ∧ k ≤ (Nat.digits 10 z).length := by
    intro z hz
    refine ⟨ho.primes _ (List.mem_append_left _ hz),?_⟩
    rw [← hk]
    apply Uniform.shift_mono
    rcases List.mem_cons.mp hz with rfl|hz
    · exact le_rfl
    · exact ((List.pairwise_cons.mp ho.sorted).1 z (List.mem_append_left _ hz)).le
  obtain ⟨l,hl,hc,hs,hg,hy⟩ := describe hw hp
  cases l with
  | nil => simp [ps] at hl
  | cons i l =>
    cases l with
    | nil => simp [ps] at hl
    | cons j l =>
      obtain ⟨h₁,h₂,_⟩ : i.p=p ∧ j.p=r ∧ ps l=u := by simpa only
        [ps_cons,List.cons.injEq] using hl
      have hi := hy i List.mem_cons_self
      rw [h₁,hk,Nat.sub_self,pow_zero] at hi
      have hj := hy j (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [h₂] at hj
      rw [← hj] at hb
      have hlen : (p::r::u).length = (i::j::l).length := by
        rw [← hl,ps,List.length_map]
      rw [← hl] at ho hf
      refine ⟨Ordered.length_le hg hi ho,fun D hd => ?_⟩
      rw [wordHeight,hlen,← hc,← hs]
      exact every_D hg hi hb ho hf hd

theorem repeated_words (hw : List.Forall₂ Balance.Word (p::r::u) bs)
    (ho : Ordered m ((p::r::u)++[q]))
    (hf : a (m*(p::r::u).prod*q) = m*(p::r::u).prod*q)
    (hk : (Nat.digits 10 p).length = k)
    (hb : 2*10^((Nat.digits 10 r).length-k)+2 ≤ a m) :
    (k+1)^2 ≤ (2*((Nat.digits 10 q).length+1)+5*(k+1))*
      (overhead m (a m) (p::r::u).length+bs.sum+extra k (p::r::u)) := by
  obtain ⟨hle,h⟩ := words_every_D hw ho hf hk hb
  exact discrete hle (cost_digits _ _ _ _) h

set_option exponentiation.threshold 1100 in
/-- Numerical specialization with no upper limit on the number of copies. -/
theorem one_thousand (hw : List.Forall₂ Balance.Word [p,r] bs)
    (ho : Ordered (3^12) [p,r,q])
    (hf : a (3^12*[p,r].prod*q) = 3^12*[p,r].prod*q)
    (hp : (Nat.digits 10 p).length = 1000) (hr : (Nat.digits 10 r).length = 1000)
    (hq : (Nat.digits 10 q).length = 10000) : 75 ≤ bs.sum := by
  have he : a (3^12) = 312 := by
    rw [a,if_neg (by decide)]
    simp only [(show Nat.Prime 3 by decide).primeFactorsList_pow]
    decide
  have hb : 2*10^((Nat.digits 10 r).length-1000)+2 ≤ a (3^12) := by
    rw [hr,he]
    decide
  have h := (words_every_D hw ho hf hp hb).2 10 (by decide)
  have hx : extra 1000 [p,r] = 0 := by simp [extra,hp,hr]
  rw [wordHeight,hx,hq,he,← mul_assoc 2] at h
  change 10^1001 ≤ (2*(3^12+312+12*2+11)*(11^2*10^bs.sum*10^0))^12 * 10^9 at h
  by_contra! hlt
  have h₁ := Nat.pow_le_pow_left (Nat.mul_le_mul_left (2*(3^12+312+12*2+11))
    (Nat.mul_le_mul_right (10^0) (Nat.mul_le_mul_left (11^2)
      (Nat.pow_le_pow_right (by decide : 0 < 10) (show bs.sum ≤ 74 by omega))))) 12
  have h₂ := h.trans (Nat.mul_le_mul_right (10^9) h₁)
  revert h₂
  decide +kernel

#print axioms words_every_D
#print axioms repeated_words
#print axioms one_thousand

end DecimalFixedPoint.PolyTail
