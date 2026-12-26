import PowerOrder

/-! # A finite two-dimensional pigeonhole argument for two different powers -/

namespace DecimalFixedPoint.Diamond

variable {w t z H i j k l D E : ℕ}

abbrev Rows (w t z : ℕ) := Fin t × Fin (2*(w*t)+4*z)

/-- Pair the rows a distance t apart. -/
def pair (p : Rows w t z) : ℕ × ℕ :=
  let x := p.1.val
  let y := p.2.val
  if y < 2*(w*x+z) then (x,w*t-w*x+y)
  else (t+x,w*x+(y-2*(w*x+z)))

private theorem pair_inj : Function.Injective (pair (w:=w) (t:=t) (z:=z)) := by
  rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩ ⟨⟨k,hk⟩,⟨l,hl⟩⟩
  simp only [pair]
  split <;> split <;> simp only [Prod.mk.injEq,Fin.mk.injEq] <;> rintro ⟨he,he'⟩
  · subst k
    omega
  · omega
  · omega
  · have : i=k := by omega
    subst k
    omega

structure Inside (w t H i j : ℕ) : Prop where
  small : j < 2*H
  lo : w*t ≤ w*i+j
  hi : w*i+j < w*t+2*H
  left : w*i ≤ w*t+j
  right : w*t+j < w*i+2*H

private theorem inside (p : Rows w t z) :
    Inside w t (w*t+z) (pair p).1 (pair p).2 := by
  rcases p with ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  have hw := Nat.mul_le_mul_left w hi.le
  simp only [pair]
  split
  · constructor <;> dsimp <;> omega
  · constructor <;> dsimp <;> simp only [mul_add] <;> omega

private theorem compare (h₁ : Inside w t H i j) (h₂ : Inside w t H k l)
    (he : 2*H ≤ E) (hd : D ≤ E) (hik : i < k)
    (hc : D*i+j ≡ D*k+l [MOD E]) :
    ∃ r s a b, 0 < r ∧ s ≤ r ∧ D*r+a=E*s+b ∧ w*r+a<2*H ∧ w*r+b<2*H := by
  have hr : D*(k-i)+l ≡ j [MOD E] := by
    apply Nat.ModEq.add_left_cancel' (D*i)
    rw [← add_assoc,← mul_add,Nat.add_sub_of_le hik.le]
    exact hc.symm
  have hj : j ≤ D*(k-i)+l := by
    have hj' : j < E := h₁.small.trans_le he
    exact (show j=(D*(k-i)+l)%E from (Nat.mod_eq_of_lt hj').symm.trans hr.symm).trans_le
      (Nat.mod_le _ _)
  obtain ⟨s,hs⟩ := (Nat.modEq_iff_dvd' hj).mp hr.symm
  have hsl : s ≤ k-i := by
    by_contra! h
    have hh := Nat.mul_le_mul_left E h
    rw [Nat.mul_succ] at hh
    have := Nat.mul_le_mul_right (k-i) hd
    have := h₂.small
    omega
  refine ⟨k-i,s,l-min j l,j-min j l,by omega,hsl,by omega,?_,?_⟩
  all_goals
    have := Nat.mul_le_mul_left w hik.le
    have := h₁.lo
    have := h₂.hi
    have := h₂.small
    have := h₁.right
    have := h₂.left
    rw [Nat.mul_sub]
    omega

theorem relation (hd : D ≤ E) (he : 2*(w*t+z) ≤ E)
    (hc : E < t*(2*(w*t)+4*z)) :
    ∃ r s a b, 0 < r ∧ s ≤ r ∧ D*r+a=E*s+b ∧
      w*r+a<2*(w*t+z) ∧ w*r+b<2*(w*t+z) := by
  have he' : 0 < E := by
    by_contra! h
    rw [show 2*(w*t)+4*z=0 by omega,mul_zero] at hc
    omega
  let g (p : Rows w t z) : Fin E := ⟨(D*(pair p).1+(pair p).2)%E,Nat.mod_lt _ he'⟩
  obtain ⟨p,q,hne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt g
    (by simpa only [Rows,Fintype.card_prod,Fintype.card_fin] using hc)
  have h' : D*(pair p).1+(pair p).2 ≡ D*(pair q).1+(pair q).2 [MOD E] := congrArg Fin.val h
  have hp := inside p
  have hq := inside q
  rcases lt_trichotomy (pair p).1 (pair q).1 with hl|hl|hl
  · exact compare hp hq he hd hl h'
  · rw [hl] at h'
    have hv := Nat.ModEq.add_left_cancel' _ h'
    exact (hne (pair_inj (Prod.ext hl
      (hv.eq_of_lt_of_lt (hp.small.trans_le he) (hq.small.trans_le he))))).elim
  exact compare hq hp he hd hl h'.symm

end DecimalFixedPoint.Diamond
