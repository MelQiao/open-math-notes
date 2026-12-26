import PolyNum
import Reduction

/-! # Reading the decimal expansion of a product of primes of different widths -/

namespace DecimalFixedPoint.PolyTail

noncomputable section

open Polynomial OeisA67599

/-- All primes in the list are appended with exponent one. -/
structure Ordered (m : ℕ) (l : List ℕ) : Prop where
  cofactor : 2 ≤ m
  sorted : l.Pairwise (· < ·)
  primes : ∀ p ∈ l, p.Prime
  before : ∀ q ∈ l, ∀ p ∈ m.primeFactors, p < q

variable {l : List Block} {i : Block} {Y m p q : ℕ} {s : List ℕ}

theorem Ordered.tail (h : Ordered m (p::s)) : Ordered (m*p) s := by
  have hp := h.primes p List.mem_cons_self
  have hm := h.cofactor
  obtain ⟨ho,hl⟩ := List.pairwise_cons.mp h.sorted
  refine ⟨hm.trans (Nat.le_mul_of_pos_right _ hp.pos),hl,
    fun _ hi => h.primes _ (List.mem_cons_of_mem _ hi),?_⟩
  intro r hr t ht
  rw [Nat.primeFactors_mul (by omega : m ≠ 0) hp.ne_zero] at ht
  rcases Finset.mem_union.mp ht with ht|ht
  · exact h.before r (List.mem_cons_of_mem _ hr) _ ht
  · rw [(Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors ht) hp).mp
      (Nat.dvd_of_mem_primeFactors ht)]
    exact ho r hr

theorem Ordered.step (h : Ordered m (p::s)) :
    a (m*p) = (a m * shift p + p)*10+1 :=
  append_prime h.cofactor (h.primes _ List.mem_cons_self) (h.before _ List.mem_cons_self)

theorem Fit.digit (h : Fit Y i) :
    (i.w:ℝ)*((entry i).u*(10*(Y:ℝ)+(entry i).r)+1/(entry i).w) = 10*i.p+1 := by
  have hw : (0:ℝ) < i.w := by exact_mod_cast h.2
  have hc : (0:ℝ) < i.c := by exact_mod_cast h.1.bot
  rw [mul_add,show (entry i).w = (i.w:ℝ) from rfl,mul_one_div_cancel hw.ne',
    show (entry i).u = (i.a:ℝ)/i.c from rfl]
  congr 1
  field_simp
  linarith only [h.linear]

theorem Fit.step (h : Fit Y i) (j : Ordered m (i.p::s)) (l : List Block) :
    (i.w:ℝ)*(code (a m) (entries (i::l))).eval (10*(Y:ℝ)) =
      (code (a (m*i.p)) (entries l)).eval (10*(Y:ℝ)) := by
  have hw : (0:ℝ) < i.w := by exact_mod_cast h.2
  rw [code,entries_cons,eval_add,bits_eval,eval_mul,eval_C,eval_pow,eval_X,
    code,eval_add,eval_mul,eval_C,eval_pow,eval_X,List.length_cons,pow_succ,j.step,h.1.width]
  rw [mul_add (i.w:ℝ),mul_add (i.w:ℝ),← mul_assoc (i.w:ℝ) (_+_),h.digit,
    show (entry i).w = (i.w:ℝ) from rfl,← mul_assoc (i.w:ℝ) (1/_),mul_one_div_cancel hw.ne']
  push_cast
  ring

theorem equation (h : Ready Y l) (ho : Ordered m (ps l++[q]))
    (hf : a (m*(ps l).prod*q) = m*(ps l).prod*q) :
    ((m:ℝ)*(ps l).prod-10)*q =
      1 + (10:ℝ)*shift q*(widths l*(code (a m) (entries l)).eval (10*(Y:ℝ))) := by
  induction l generalizing m with
  | nil =>
    change a (m*1*q) = m*1*q at hf
    rw [mul_one,Ordered.step (s := []) ho] at hf
    have he : ((a m:ℝ)*shift q+q)*10+1 = (m:ℝ)*q := by exact_mod_cast hf
    change ((m:ℝ)*((1:ℕ):ℝ)-10)*q =
      1 + (10:ℝ)*shift q*(((1:ℕ):ℝ)*(code (a m) []).eval (10*(Y:ℝ)))
    simp only [code,bits,List.length_nil,pow_zero,eval_add,eval_mul,eval_C,eval_zero,
      eval_one,Nat.cast_one]
    linarith only [he]
  | cons i l ih =>
    rw [ps_cons,List.cons_append] at ho
    rw [ps_cons,List.prod_cons,← mul_assoc m] at hf
    rw [ps_cons,List.prod_cons,Nat.cast_mul,← mul_assoc (m:ℝ),← Nat.cast_mul,
      ih h.tail ho.tail hf,widths_cons,Nat.cast_mul,mul_comm (i.w:ℝ),mul_assoc (widths l:ℝ),
      h.head.step ho]

theorem hit (h : Ready Y l) (ho : Ordered m (ps l++[q]))
    (hf : a (m*(ps l).prod*q) = m*(ps l).prod*q) {r s D : ℕ}
    (he : s*(10*shift q) = r*(10*Y)^D) :
    Hit (divisor m l)
      (C ((s:ℝ)*scale l)+X^D*(C ((r:ℝ)*((scale l:ℝ)*widths l))*code (a m) (entries l)))
      (10*Y) := by
  have hv : (s:ℝ)*(10*shift q) = (r:ℝ)*(10*Y)^D := by exact_mod_cast he
  refine ⟨(s:ℤ)*q,?_⟩
  simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X]
  push_cast
  rw [h.eval_divisor]
  calc
    _ = (scale l:ℝ)*s +
        (scale l:ℝ)*((r:ℝ)*(10*Y)^D)*(widths l*(code (a m) (entries l)).eval (10*(Y:ℝ))) := by
      ring
    _ = (scale l:ℝ)*s*(1+(10:ℝ)*shift q*
        (widths l*(code (a m) (entries l)).eval (10*(Y:ℝ)))) := by rw [← hv];ring
    _ = _ := by rw [← equation h ho hf];ring

end

end DecimalFixedPoint.PolyTail

