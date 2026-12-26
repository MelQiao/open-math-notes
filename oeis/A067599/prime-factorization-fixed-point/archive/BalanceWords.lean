import Balance
import AffineBlocks

/-! # One repeated word at any position in each of several prime factors -/

namespace DecimalFixedPoint.Balance

open OeisA67599

/-- The decimal expansion of p is a prefix, t copies of a nonempty word,
and a suffix. The description length b counts one copy of the word. -/
def Word (p b : ℕ) : Prop :=
  ∃ i w j P W s t : ℕ, b = i+w+j ∧ 0 < w ∧ 0 < t ∧
    P < 10^i ∧ W < 10^w ∧ s < 10^j ∧ (0 < P ∨ 0 < W) ∧
    p = Affine.copies P W w t*10^j+s ∧ (Nat.digits 10 p).length = i+w*t+j

variable {X m p b q A k : ℕ} {l : List Block} {ps bs : List ℕ}

theorem block_of_word (hp : p.Prime) (hx : shift p = X) (hw : Word p b) :
    ∃ j : Block, j.p=p ∧ j.h=10^b ∧ Fit X j := by
  have hm := hp.pos
  rcases le_or_gt X (10^b) with h|h
  · have hp' : p < X := (lt_shift _).trans_eq hx
    refine ⟨⟨p,1,(p:ℤ)-X,1,10^b⟩,rfl,rfl,hm,hx,?_,Nat.one_pos,Nat.one_pos,?_,?_,?_⟩
    all_goals (dsimp only; omega)
  obtain ⟨i,w,j,P,W,s,t,rfl,hw,_,hP,hW,hs,hh,he,hl⟩ := hw
  obtain ⟨a,c,y,he',ha,ha',hy,hc⟩ := Affine.description hw hP hW hs hh he hl
  rw [hx] at he'
  have hc' : 0 < c := by
    by_contra! hc'
    rw [show c=0 by omega] at he'
    have hl := Nat.le_mul_of_pos_left X ha
    zify at hl
    norm_num at he'
    omega
  exact ⟨⟨p,a,y,c,10^(i+w+j)⟩,rfl,rfl,hm,hx,he',ha,hc',ha',hy,hc⟩

private theorem many (hw : List.Forall₂ Word ps bs)
    (hp : ∀ p ∈ ps, p.Prime ∧ shift p=X) :
    ∃ l : List Block, l.map Block.p=ps ∧ cost l=10^bs.sum ∧ Good X l := by
  induction hw with
  | nil => exact ⟨[],rfl,rfl,by simp [Good]⟩
  | @cons p b ps bs hw _ ih =>
    obtain ⟨hp₀,hp₁⟩ := hp p List.mem_cons_self
    obtain ⟨j,hj,hh,hf⟩ := block_of_word hp₀ hp₁ hw
    obtain ⟨l,hl,hc,hg⟩ := ih (fun r hr => hp _ (List.mem_cons_of_mem _ hr))
    refine ⟨j::l,by rw [List.map_cons,hj,hl],?_,?_⟩
    · change j.h*cost l=_
      rw [List.sum_cons,pow_add,hh,hc]
    · intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · exact hf
      · exact hg _ hr

private theorem coefficient (r : ℕ) : 20^r * (r+1)^2 ≤ 10^(2*r) := by
  calc
    _ ≤ 20^r * (2^r)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self _)
    _ = 80^r := by rw [← pow_mul,mul_comm r, pow_mul,← mul_pow];rfl
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _

theorem digits (h : 10^k ≤ limit m A l) (hc : cost l=10^b) :
    k < 2*b+(Nat.digits 10 m).length+(Nat.digits 10 A).length+3*(l.length+1) := by
  have hh : 10^k < 10^(2*b+(Nat.digits 10 m).length+
      (Nat.digits 10 A).length+3*(l.length+1)) := by
    apply lt_of_le_of_lt h
    unfold limit
    rw [hc]
    calc
      _ = m*(A+1)*(20^l.length*(l.length+1)^2)*(10^b)^2*10^(l.length+3) := by ring
      _ < shift m*shift A*10^(2*l.length)*(10^b)^2*10^(l.length+3) := by
        apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
        apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
        exact Nat.mul_lt_mul_of_lt_of_le
          (Nat.mul_lt_mul_of_lt_of_le (lt_shift m) (lt_shift A) (shift_pos A))
          (coefficient _) (by positivity)
      _ = _ := by
        unfold shift
        rw [← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add]
        congr 1
        omega
  exact lt_of_not_ge (fun he => not_le.mpr hh (Nat.pow_le_pow_right (by decide) he))

/-- No restriction on the prefix m other than m ≥ 2 and the order of its
primes. The final prime q needs no description at all. -/
theorem repeated_words (hs : ps ≠ []) (hw : List.Forall₂ Word ps bs)
    (ht : Last m (10^k) (ps++[q]))
    (ha : a (m*(ps++[q]).prod) = m*(ps++[q]).prod) :
    k < 2*bs.sum+(Nat.digits 10 m).length+(Nat.digits 10 (a m)).length+3*(ps.length+1) := by
  obtain ⟨l,rfl,hc,hg⟩ := many hw (fun p hp =>
    ⟨ht.primes _ (List.mem_append_left _ hp),ht.width _ (List.mem_append_left _ hp)⟩)
  have hl : l ≠ [] := by rintro rfl; exact hs rfl
  rw [List.length_map]
  exact digits (bound hl hg (q := q) ht ha) hc

#print axioms repeated_words

end DecimalFixedPoint.Balance
