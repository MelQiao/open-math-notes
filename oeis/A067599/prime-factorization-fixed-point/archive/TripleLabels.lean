import TripleBases

/-! # Four exponents giving a short equality of weighted sums -/

namespace DecimalFixedPoint.Triple

variable {s D E F : ℕ}

private abbrev Box (s : ℕ) := Fin s × Fin s × Fin s × Fin s

private def cell (D E F : ℕ) (x : Box s) : Fin (s*(1+D+E+F)) :=
  ⟨x.1.val+D*x.2.1.val+E*x.2.2.1.val+F*x.2.2.2.val, by
    linarith only [x.1.isLt,Nat.mul_le_mul_left D x.2.1.isLt.le,
      Nat.mul_le_mul_left E x.2.2.1.isLt.le,Nat.mul_le_mul_left F x.2.2.2.isLt.le]⟩

/-- A short relation depending only on the exponents, not on any prime. -/
theorem labels (hs : 1+D+E+F < s^3) :
    ∃ i < 2*s, ∃ j < 2*s, ∃ k < 2*s, ∃ l < 2*s,
    (i = s ∧ j = s ∧ k = s ∧ l = s → False) ∧
    i + D*s + E*s + F*s = s + D*j + E*k + F*l := by
  have hp : 0 < s := Nat.pos_of_ne_zero (fun h => by simp [h] at hs)
  obtain ⟨x,y,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt (cell (s := s) D E F) (by
    simp only [Box,Fintype.card_prod,Fintype.card_fin]
    convert Nat.mul_lt_mul_of_pos_left hs hp using 1
    ring)
  rcases x with ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩⟩
  rcases y with ⟨⟨e,he'⟩,⟨f,hf⟩,⟨g,hg⟩,⟨h,hh⟩⟩
  simp only [cell,Fin.mk.injEq] at he
  refine ⟨a+(s-e),by omega,f+(s-b),by omega,g+(s-c),by omega,h+(s-d),by omega,?_,?_⟩
  · intro heq
    apply hn
    simp only [Prod.mk.injEq,Fin.mk.injEq]
    omega
  · linarith only [he,Nat.sub_add_cancel he'.le,congrArg (D*·) (Nat.sub_add_cancel hb.le),
      congrArg (E*·) (Nat.sub_add_cancel hc.le),congrArg (F*·) (Nat.sub_add_cancel hd.le)]

end DecimalFixedPoint.Triple
