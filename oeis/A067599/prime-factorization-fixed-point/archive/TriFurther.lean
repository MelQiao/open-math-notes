import TriNext
import Tri239
import Tri262

/-! # Three exceptions left below 566,270 digits in the table -/

namespace DecimalFixedPoint.Tri

theorem further {x : Family} (hx : x ∈ catalogue.live) {i : ℕ} (hp : (x.term i).Prime) :
    345812 ≤ (Nat.digits 10 (x.term i)).length := by
  refine bound_of_tests (by decide) ?_ hx hp
  intro d b c hr hd
  simp only [shortlist, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩
  · exact test239
  · exact test262
  all_goals omega

theorem further_digits {p r q u v : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (hpr : p < r) (hrq : r < q) (hu : 1 ≤ u) (hv : 2 ≤ v) (hrep : 2 ≤ u ∨ 3 ≤ v)
    (ha : OeisA67599.a (p^u*r^v*q) = p^u*r^v*q) :
    345812 ≤ (Nat.digits 10 q).length := by
  obtain ⟨x,hx,_,_,_,_,i,rfl⟩ := (classify hp hr hq hpr hrq hu hv hrep).mp ha
  exact further hx hq

#print axioms further_digits

end DecimalFixedPoint.Tri

