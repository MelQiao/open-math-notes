import TriFamilies
import TriFermat

/-! # No prime of fewer than 239,790 digits in the 389 progressions -/

namespace DecimalFixedPoint.Tri

private def factor (d : ℕ) : ℕ :=
  match d with
  | 162334 => 27689
  | 164366 => 180111666256421
  | 172451 => 1759
  | 174552 => 152117
  | 179136 => 5843
  | 187194 => 7061
  | 192335 => 1703
  | 199544 => 2279676337
  | 203453 => 23
  | 209724 => 657007
  | 212377 => 6941
  | 229863 => 8359
  | 231539 => 101209279
  | 232084 => 8047
  | 235772 => 7040657339783
  | 237979 => 13
  | _ => 0

private def testWidth (x : Family) (i : ℕ) : Bool :=
  let d := x.d+x.h*i
  if d < 158993 ∨ 239790 ≤ d then true
  else if d = 158993 ∧ x.c = 3424120 ∧ x.m-10 = 4704551 then true
  else proper (x.m-10) x.c d (factor d)

private def testFamily (x : Family) : Bool :=
  decide (239790 ≤ x.d+x.h*6) && (List.range 6).all (testWidth x)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem closed : catalogue.live.all testFamily = true := by decide +kernel

theorem large {x : Family} (hx : x ∈ catalogue.live) {i : ℕ} (hp : (x.term i).Prime) :
    239790 ≤ (Nat.digits 10 (x.term i)).length := by
  obtain ⟨ht,hs⟩ := Tree.feasible verified hx
  have hv := hs i hp
  rw [ht.digits i]
  by_contra! h
  have hc := List.all_eq_true.mp closed x hx
  rw [testFamily,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hi : i < 6 := by
    by_contra! h'
    exact h.not_ge (hc.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h') _))
  have hf := List.all_eq_true.mp hc.2 i (List.mem_range.mpr hi)
  simp only [testWidth,if_neg (not_or.mpr ⟨hv.not_gt,h.not_ge⟩)] at hf
  by_cases e : x.d+x.h*i = 158993 ∧ x.c = 3424120 ∧ x.m-10 = 4704551
  · rw [Family.term,e.1,e.2.1,e.2.2] at hp
    exact exceptional hp
  rw [if_neg e] at hf
  exact all_composite (h := 0) hf
    (by rw [powMod_eq _ _ _ _ (by decide),pow_zero]) (by decide) 0 hp

theorem min_digits {p r q u v : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (hpr : p < r) (hrq : r < q) (hu : 1 ≤ u) (hv : 2 ≤ v) (hrep : 2 ≤ u ∨ 3 ≤ v)
    (ha : OeisA67599.a (p^u*r^v*q) = p^u*r^v*q) :
    239790 ≤ (Nat.digits 10 q).length := by
  obtain ⟨x,hx,_,_,_,_,i,rfl⟩ := (classify hp hr hq hpr hrq hu hv hrep).mp ha
  exact large hx hq

end DecimalFixedPoint.Tri
