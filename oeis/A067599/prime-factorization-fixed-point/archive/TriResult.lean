import TriBounds
import TriMath

/-! # Exact correspondence between feasible widths and the listed progressions -/

namespace DecimalFixedPoint.Tri
open OeisA67599

variable {x : Family} {d p u r v q : ℕ}

theorem Certified.code (h : Certified x) : x.c = 10*a x.m :=
  coeff_eq h.left h.right h.lt h.limit h.ulo h.uhi h.vlo h.vhi

theorem Certified.widths (h : Certified x) (hd : 1 ≤ d) :
    Progression.fits x.m d ↔ ∃ i : ℕ, d = x.d+x.h*i := by
  have hw : Progression.fits x.m x.d := by
    rw [Progression.fits,← h.code]
    exact h.fits
  rw [Progression.fits_iff hw,Progression.period,h.period]
  constructor
  · intro he
    have hlo : x.d ≤ d := by
      by_contra! hs
      have hv := (Nat.modEq_iff_dvd' hs.le).mp he.symm
      have ht := Nat.le_of_dvd (by omega : 0 < x.d-d) hv
      have := h.width
      omega
    obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' hlo).mp he
    exact ⟨i,by omega⟩
  · rintro ⟨i,rfl⟩
    rw [Nat.modEq_iff_dvd' (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    exact dvd_mul_right _ _

theorem Certified.digits (h : Certified x) (i : ℕ) :
    (Nat.digits 10 (x.term i)).length = x.d+x.h*i := by
  have hd := h.first
  have hw := (h.widths (d := x.d+x.h*i) (by omega)).mpr ⟨i,rfl⟩
  have hlo := h.lo
  have hhi := h.hi
  rw [h.code] at hlo hhi
  have ht := Progression.digits hw (by omega) hlo (by omega)
  rw [Family.term,h.code]
  exact ht

theorem Certified.above (h : Certified x) (i : ℕ) : x.r < x.term i := by
  have hd := h.digits i
  have := h.first
  have hq : 10^5 ≤ x.term i :=
    (Nat.lt_digits_length_iff (b := 10) (k := 5) (by decide) _).mp (by omega)
  exact h.limit.trans_le hq

private theorem max_prime (hp : p.Prime) (hr : r.Prime) (hpr : p < r) (hrq : r < q)
    (u v : ℕ) (z : ℕ) (hz : z ∈ (p^u*r^v).primeFactors) : z < q := by
  have hz' := Nat.prime_of_mem_primeFactors hz
  rcases hz'.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hz) with h | h
  · have := (Nat.prime_dvd_prime_iff_eq hz' hp).mp (hz'.dvd_of_dvd_pow h)
    omega
  · have := (Nat.prime_dvd_prime_iff_eq hz' hr).mp (hz'.dvd_of_dvd_pow h)
    omega

theorem Certified.fixed (h : Certified x) {i : ℕ} (hq : (x.term i).Prime) :
    a (x.m*x.term i) = x.m*x.term i := by
  have hlo := h.lo
  have hh := h.above i
  have hp := h.first
  rw [last_prime_iff (by omega : 2 ≤ x.m) hq (max_prime h.left h.right h.lt hh x.u x.v)]
  rw [shift,h.digits,← h.code,Family.term]
  have hw := (h.widths (d := x.d+x.h*i) (by omega)).mpr ⟨i,rfl⟩
  rw [Progression.fits,← h.code] at hw
  exact Nat.mul_div_cancel' hw

theorem Certified.identify (h : Certified x) (hd : 1 ≤ d)
    (he : (x.m-10)*q = x.c*10^d+1) :
    ∃ i, d = x.d+x.h*i ∧ q = x.term i := by
  have hw : Progression.fits x.m d := by
    rw [Progression.fits,← h.code,← he]
    exact dvd_mul_right _ _
  obtain ⟨i,rfl⟩ := (h.widths hd).mp hw
  refine ⟨i,rfl,?_⟩
  have := h.lo
  rw [Family.term,← he,Nat.mul_div_cancel_left _ (by omega : 0 < x.m-10)]

namespace Tree

variable {t : Tree}

theorem feasible (h : t.valid = true) (hx : x ∈ t.live) :
    Certified x ∧ ∀ i, (x.term i).Prime → 158993 ≤ x.d+x.h*i := by
  obtain ⟨w,hw,_,rfl⟩ := live_iff.mp hx
  obtain ⟨hc,hn⟩ := Record.sound (sound h hw)
  exact ⟨hc,fun i hi => (hn i hi).2⟩

theorem produces (h : t.valid = true) (hx : x ∈ t.live)
    {i : ℕ} (hq : (x.term i).Prime) :
    x.r < x.term i ∧ a (x.m*x.term i) = x.m*x.term i ∧
      158993 ≤ (Nat.digits 10 (x.term i)).length := by
  obtain ⟨hc,hn⟩ := feasible h hx
  exact ⟨hc.above _,hc.fixed hq,(hc.digits i).symm ▸ hn i hq⟩

theorem classify (ht : t.valid = true) (hs : (scan t).accept = true)
    (hp : p.Prime) (hr : r.Prime) (hq : q.Prime) (hpr : p < r) (hrq : r < q)
    (hu : 1 ≤ u) (hv : 2 ≤ v) (hrep : 2 ≤ u ∨ 3 ≤ v) :
    a (p^u*r^v*q) = p^u*r^v*q ↔
      ∃ x ∈ t.live, x.p = p ∧ x.u = u ∧ x.r = r ∧ x.v = v ∧ ∃ i, q = x.term i := by
  constructor
  · intro ha
    have hm : 2 ≤ p^u*r^v :=
      (hp.two_le.trans (Nat.le_self_pow (by omega : u ≠ 0) p)).trans
        (Nat.le_mul_of_pos_right _ (pow_pos hr.pos _))
    have he := (last_prime_iff hm hq (max_prime hp hr hpr hrq u v)).mp ha
    obtain ⟨hlo,hhi⟩ := prefix_range hq he
    let d := (Nat.digits 10 q).length
    have hd : Progression.fits (p^u*r^v) d := ⟨q,he.symm⟩
    obtain ⟨w,hw,hp',hu',hr',hv'⟩ := lookup hs hp hr hpr hu hv hrep hlo hhi hd
    obtain ⟨hc,hn⟩ := Record.sound (sound ht hw)
    have hme : w.x.m = p^u*r^v := by rw [Family.m,hp',hu',hr',hv']
    have hd' : 1 ≤ d := (Nat.lt_digits_length_iff (b := 10) (k := 0)
      (by decide) q).mpr (by rw [pow_zero]; exact hq.pos)
    obtain ⟨i,_,hi⟩ := hc.identify (q := q) hd' (by rw [hc.code,hme]; exact he)
    have hf := (hn i (hi ▸ hq)).1
    exact ⟨w.x,live_iff.mpr ⟨w,hw,hf,rfl⟩,hp',hu',hr',hv',i,hi⟩
  · rintro ⟨x,hx,rfl,rfl,rfl,rfl,i,rfl⟩
    exact (feasible ht hx).1.fixed hq

end Tree
end DecimalFixedPoint.Tri
