import TriKeys
import TriResult
import TriRows
import TriCoverage

/-!
# The three-prime case with a repeated penultimate factor

For n = p^u r^v q, p < r < q prime, v ≥ 2 and u+v ≥ 4,
the prefix and integrality conditions give 713 progressions. Exactly
324 of the recorded progressions carry a verified uniform divisor.
Every prime term in the remaining list gives a genuine fixed point.
-/

namespace DecimalFixedPoint.Tri

open OeisA67599

variable {p u r v q d : ℕ}

theorem constant_factor {w : Record} (hw : w ∈ catalogue.rows) (hf : w.f ≠ 0) (i : ℕ) :
    1 < w.f ∧ w.f < w.x.term i ∧ w.f ∣ w.x.term i ∧ ¬(w.x.term i).Prime := by
  have h := Tree.sound verified hw
  obtain ⟨_,hn⟩ := Record.sound h
  simp only [Record.valid,Bool.and_eq_true,if_neg hf,decide_eq_true_eq] at h
  have hp := h.2.1
  have hs := h.2.2
  have hc := h.1.2
  rw [proper,Bool.and_eq_true,decide_eq_true_eq] at hp
  rw [checkOrder,Bool.and_eq_true,decide_eq_true_eq] at hc
  rw [powMod_eq _ _ _ _ hc.1.2.1] at hs
  have hmod : 10^w.x.h ≡ 1 [MOD (w.x.m-10)*w.f] := hs
  have hmul := (hmod.pow i).mul_left (10^w.x.d)
  rw [← pow_mul,← pow_add,one_pow,mul_one] at hmul
  have hd := (hmul.mul_left w.x.c).add_right 1
  have hdiv := (hd.dvd_iff (dvd_refl _)).mpr (divisible_sound hp.2)
  have hb := dvd_trans (dvd_mul_right _ _) hdiv
  refine ⟨hp.1.1,?_,(Nat.dvd_div_iff_mul_dvd hb).mpr hdiv,fun hq => hf (hn i hq).1⟩
  apply Nat.lt_of_mul_lt_mul_left (a := w.x.m-10)
  rw [Family.term,Nat.mul_div_cancel' hb]
  exact Nat.lt_succ_of_le (hp.1.2.2.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0 < 10) (hp.1.2.1.trans (Nat.le_add_right _ _)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blocked : (catalogue.rows.filter (fun w => w.f != 0)).length = 324 := by decide +kernel

theorem integral_iff (hp : p.Prime) (hr : r.Prime) (hpr : p < r)
    (hu : 1 ≤ u) (hv : 2 ≤ v) (hrep : 2 ≤ u ∨ 3 ≤ v) (hd : 1 ≤ d) :
    (10*a (p^u*r^v)+10 < p^u*r^v ∧ p^u*r^v ≤ 100*a (p^u*r^v)+10 ∧
      Progression.fits (p^u*r^v) d) ↔
      ∃ w ∈ catalogue.rows, w.x.p = p ∧ w.x.u = u ∧ w.x.r = r ∧ w.x.v = v ∧
        ∃ i, d = w.x.d+w.x.h*i := by
  constructor
  · rintro ⟨hlo,hhi,hf⟩
    obtain ⟨w,hw,hp',hu',hr',hv'⟩ := lookup exhaustive hp hr hpr hu hv hrep hlo hhi hf
    have hc := (Record.sound (Tree.sound verified hw)).1
    exact ⟨w,hw,hp',hu',hr',hv',(hc.widths hd).mp
      (by rw [Family.m,hp',hu',hr',hv']; exact hf)⟩
  · rintro ⟨w,hw,rfl,rfl,rfl,rfl,hi⟩
    have hc := (Record.sound (Tree.sound verified hw)).1
    have hlo := hc.lo
    have hhi := hc.hi
    rw [hc.code] at hlo hhi
    exact ⟨hlo,show w.x.m ≤ 100*a w.x.m+10 by omega,(hc.widths hd).mpr hi⟩

theorem classify (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (hpr : p < r) (hrq : r < q) (hu : 1 ≤ u) (hv : 2 ≤ v) (hrep : 2 ≤ u ∨ 3 ≤ v) :
    a (p^u*r^v*q) = p^u*r^v*q ↔
      ∃ x ∈ catalogue.live, x.p = p ∧ x.u = u ∧ x.r = r ∧ x.v = v ∧ ∃ i, q = x.term i :=
  Tree.classify verified exhaustive hp hr hq hpr hrq hu hv hrep

theorem min_width (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (hpr : p < r) (hrq : r < q) (hu : 1 ≤ u) (hv : 2 ≤ v) (hrep : 2 ≤ u ∨ 3 ≤ v)
    (ha : a (p^u*r^v*q) = p^u*r^v*q) : 158993 ≤ (Nat.digits 10 q).length := by
  obtain ⟨x,hx,_,_,_,_,i,rfl⟩ := (classify hp hr hq hpr hrq hu hv hrep).mp ha
  exact (Tree.produces verified hx hq).2.2

/-- The right-hand side is solely a primality question. -/
theorem exists_iff :
    (∃ p r q u v : ℕ, p.Prime ∧ r.Prime ∧ q.Prime ∧ p < r ∧ r < q ∧
      1 ≤ u ∧ 2 ≤ v ∧ (2 ≤ u ∨ 3 ≤ v) ∧ a (p^u*r^v*q) = p^u*r^v*q) ↔
      ∃ x ∈ catalogue.live, ∃ i, (x.term i).Prime := by
  constructor
  · rintro ⟨p,r,q,u,v,hp,hr,hq,hpr,hrq,hu,hv,hrep,ha⟩
    obtain ⟨x,hx,_,_,_,_,i,rfl⟩ := (classify hp hr hq hpr hrq hu hv hrep).mp ha
    exact ⟨x,hx,i,hq⟩
  · rintro ⟨x,hx,i,hq⟩
    have hc := (Tree.feasible verified hx).1
    exact ⟨x.p,x.r,x.term i,x.u,x.v,hc.left,hc.right,hq,hc.lt,hc.above i,hc.ulo,
      hc.vlo,hc.rep,hc.fixed hq⟩

end DecimalFixedPoint.Tri
