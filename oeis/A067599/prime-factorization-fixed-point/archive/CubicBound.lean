import CubicForce
import PolyGrowth

/-! # Three final singletons with no restriction on the widths of the two gaps -/

namespace DecimalFixedPoint.PolyTail

open Polynomial OeisA67599

variable {m Y k q R g : ℕ} {i j : Block}

private theorem large_cofactor (ho : Ordered m (ps [i,j]++[q])) :
    10 < m*(ps [i,j]).prod := by
  have hi := (ho.primes _ List.mem_cons_self).two_le
  have hj := (List.pairwise_cons.mp ho.sorted).1 j.p (by simp)
  have hk : 3 ≤ j.p := by omega
  change 10 < m*(i.p*(j.p*1))
  rw [mul_one]
  exact lt_of_lt_of_le (by decide : 10 < 2*(2*3)) (Nat.mul_le_mul ho.cofactor
    (Nat.mul_le_mul hi hk))

theorem cubic_case (h : Ready Y [i,j]) (hi : i.w = 1) (hw : j.w = 10^g)
    (ho : Ordered m (ps [i,j]++[q]))
    (hf : a (m*(ps [i,j]).prod*q) = m*(ps [i,j]).prod*q)
    (hb : a m < 2*j.w+2) (hr : 1 ≤ R) (he : shift q = R*Y) :
    10*Y ≤ (2*height m (a m) [i,j])^3*R := by
  by_contra! hu
  obtain ⟨d,e,ht⟩ := evaluated h ho hf (by simp) hr he hu
  have hs : (scale [i,j]:ℝ) ≠ 0 := by exact_mod_cast h.pos.2.2.1.ne'
  have hq : d+e = ((q:ℚ):ℝ) := by
    have hp : (m:ℝ)*(ps [i,j]).prod-10 ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast large_cofactor ho))
    have hx := ht 1
    simp only [mul_one,h.eval_divisor,← equation h ho hf] at hx
    rw [mul_assoc] at hx
    rw [Rat.cast_natCast]
    exact mul_left_cancel₀ hp (mul_left_cancel₀ hs hx)
  have hj := h.tail.head
  have hy : ∃ c w : ℚ, c+w = q ∧ Cubic.Match m ((a m:ℚ)*(10*Y))
      ((j.w:ℚ)*(10*Y)) (10*shift q) (intercept i) (intercept j) c (slope i Y) (slope j Y) w := by
    apply Cubic.rational hq
    intro t
    push_cast
    have ht' := ht t
    rw [h.divisor_arg,h.code_arg hi,mul_assoc (scale [i,j]:ℝ)] at ht'
    exact mul_left_cancel₀ hs ht'
  obtain ⟨c,w,hc,hm⟩ := hy
  have hf' : a (m*(i.p*j.p)*q) = m*(i.p*j.p)*q := by
    change a (m*(i.p*(j.p*1))*q) = m*(i.p*(j.p*1))*q at hf
    simpa only [mul_one] using hf
  exact Cubic.reject (r := i.p) (s := j.p) ho hf' hj.1.width hw hb
    h.head.rational_value hj.rational_value hc hm

theorem cubic (h : Ready (10^k) [i,j]) (hi : i.w = 1)
    (ho : Ordered m (ps [i,j]++[q]))
    (hf : a (m*(ps [i,j]).prod*q) = m*(ps [i,j]).prod*q) :
    10^(k+1) ≤ (2*height m (a m) [i,j])^3*10^((Nat.digits 10 q).length-k) := by
  have hle := Ordered.length_le h hi ho
  rcases le_or_gt (2*j.w+2) (a m) with hb|hb
  · have ht := every_D h hi hb ho hf (show 0 < 1 by decide)
    rw [show gap k (Nat.digits 10 q).length 1 = (Nat.digits 10 q).length-k by
      unfold gap
      omega] at ht
    exact ht
  have hs : k ≤ (Nat.digits 10 j.p).length := by
    have hx := h.head.1.width
    rw [hi,one_mul] at hx
    rw [← Nat.pow_right_injective (by decide : 2 ≤ 10) hx]
    exact Uniform.shift_mono ((List.pairwise_cons.mp ho.sorted).1 j.p (by simp)).le
  have hw : j.w = 10^((Nat.digits 10 j.p).length-k) := by
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 10^k)
    rw [← h.tail.head.1.width,← pow_add,Nat.sub_add_cancel hs]
    rfl
  rw [pow_succ']
  apply cubic_case h hi hw ho hf hb (one_le_pow₀ (by decide))
  rw [← pow_add,Nat.sub_add_cancel hle]
  rfl

#print axioms cubic

end DecimalFixedPoint.PolyTail
