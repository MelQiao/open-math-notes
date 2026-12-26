import CubicDigits
import CubicIdentity

/-! # Evaluating the two specified affine blocks with a rescaled variable -/

namespace DecimalFixedPoint.PolyTail

open Polynomial OeisA67599

variable {i j : Block} {Y : ℕ}

def intercept (i : Block) : ℚ := i.b / (i.c:ℚ)
def slope (i : Block) (Y : ℕ) : ℚ := (i.a:ℚ)*i.w*Y/i.c

noncomputable def atArg (i : Block) (Y : ℕ) (t : ℝ) : ℝ :=
  (intercept i:ℝ)+(slope i Y:ℝ)*t

theorem Fit.rational_value (h : Fit Y i) : intercept i + slope i Y = i.p := by
  have hc : (0:ℚ) < i.c := by exact_mod_cast h.1.bot
  have he : (i.c:ℚ)*i.p = (i.a:ℚ)*(i.w*Y)+i.b := by exact_mod_cast h.1.eqn
  unfold intercept slope
  field_simp
  linarith only [he]

theorem Fit.digit_arg (h : Fit Y i) (t : ℝ) :
    (i.w:ℝ)*((entry i).u*(10*Y*t+(entry i).r)+1/(entry i).w) =
      10*atArg i Y t+1 := by
  have ha : (0:ℝ) < i.a := by exact_mod_cast h.1.top
  have hw : (0:ℝ) < i.w := by exact_mod_cast h.2
  have hc : (0:ℝ) < i.c := by exact_mod_cast h.1.bot
  simp only [entry,atArg,intercept,slope]
  push_cast
  field_simp
  ring

theorem Fit.num_arg (h : Fit Y i) (t : ℝ) :
    (num i).eval (10*Y*t) = 10*(i.c:ℝ)*atArg i Y t := by
  have hc : (0:ℝ) < i.c := by exact_mod_cast h.1.bot
  simp only [num,eval_add,eval_mul,eval_C,eval_X,atArg,intercept,slope]
  push_cast
  field_simp
  ring

theorem Fit.bits_arg (h : Fit Y i) (l : List Entry) (t : ℝ) :
    (i.w:ℝ)*(bits (entry i::l)).eval (10*Y*t) =
      (10*atArg i Y t+1)*(10*Y*t)^l.length + (bits l).eval (10*Y*t) := by
  have hw : (0:ℝ) < i.w := by exact_mod_cast h.2
  rw [bits_eval,mul_add,← mul_assoc,h.digit_arg,← mul_assoc (i.w:ℝ),
    show (entry i).w = (i.w:ℝ) from rfl,mul_one_div_cancel hw.ne',one_mul]

theorem Ready.code_arg (h : Ready Y [i,j]) (hi : i.w = 1) (A : ℕ) (t : ℝ) :
    (widths [i,j]:ℝ)*(code A (entries [i,j])).eval (10*Y*t) =
      (A*(10*(Y:ℝ))*t+10*atArg i Y t+1)*(j.w*(10*(Y:ℝ)))*t+10*atArg j Y t+1 := by
  have h₁ := h.head.bits_arg [entry j] t
  rw [hi,Nat.cast_one,one_mul] at h₁
  rw [code,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  simp only [entries,List.map_cons,List.map_nil,List.length_cons,List.length_nil,h₁,
    widths_cons,hi,one_mul,show widths [] = 1 from rfl,mul_one]
  rw [mul_add,mul_add (j.w:ℝ),h.tail.head.bits_arg]
  simp only [bits,eval_zero,List.length_nil]
  ring

theorem Ready.divisor_arg (h : Ready Y [i,j]) (m : ℕ) (t : ℝ) :
    (divisor m [i,j]).eval (10*Y*t) =
      (scale [i,j]:ℝ)*(m*atArg i Y t*atArg j Y t-10) := by
  rw [divisor,eval_sub,eval_mul,eval_C,eval_C,h.head.linearProduct_cons,
    h.tail.head.linearProduct_cons,eval_mul,eval_mul,h.head.num_arg,h.tail.head.num_arg]
  simp only [linearProduct,entries,offsetsOf,List.map_nil,factors_nil,eval_mul,eval_C,eval_one,
    show tops [] = 1 from rfl,scale_cons, show scale [] = 1 from rfl]
  push_cast
  ring

end DecimalFixedPoint.PolyTail
