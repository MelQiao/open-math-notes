import CycleTable

/-! # Split large divisor trees before reducing the Boolean tests -/

namespace DecimalFixedPoint.ShortCycle

theorem merge {p x : ℕ} {f : ℕ → Bool} {l : List ℕ}
    (h : visit f l x=false) (h' : visit f l (x*p)=false) :
    visit f (p::l) x=false := by rw [visit,h,h',Bool.false_or]

theorem from_tree (h : ℕ) (l : List ℕ)
    (h₁ : (decide (l.prod=10^h-1) && (l.all fun p => catalog.contains p)) = true)
    (h₂ : visit (fun b => matchCode b h) l 1=false) : excludes h := by
  apply exclude h l
  rw [verify,h₁,h₂]
  rfl

end DecimalFixedPoint.ShortCycle
