import PolyData

/-! # The denominator polynomial -/

namespace DecimalFixedPoint.PolyTail

noncomputable section

open Polynomial

variable {l : List Block} {i : Block} {Y m : ℕ}

/-- Numerator after multiplying a single affine factor by 10 c. -/
def num (i : Block) : ℝ[X] := C ((i.a:ℝ)*i.w)*X + C (10*(i.b:ℝ))

def linearProduct (l : List Block) : ℝ[X] :=
  C (tops l:ℝ)*factors (offsetsOf (entries l))

def divisor (m : ℕ) (l : List Block) : ℝ[X] :=
  C (m:ℝ)*linearProduct l-C (10*(scale l:ℝ))

theorem Fit.factor (h : Fit Y i) :
    num i = C ((i.a:ℝ)*i.w)*(X+C (entry i).r) := by
  have ha : (0:ℝ) < i.a := by exact_mod_cast h.1.top
  have hw : (0:ℝ) < i.w := by exact_mod_cast h.2
  simp only [num,entry,mul_add,← map_mul,mul_div_cancel₀ _ (by positivity : (i.a:ℝ)*i.w ≠ 0)]

theorem Fit.linearProduct_cons (h : Fit Y i) (l : List Block) :
    linearProduct (i::l) = num i * linearProduct l := by
  rw [linearProduct,h.factor,tops_cons,entries_cons,offsets_cons,factors_cons,
    Nat.cast_mul,Nat.cast_mul,map_mul,linearProduct]
  ring

theorem Fit.num_cap (h : Fit Y i) : Cap (num i) (11*(i.h:ℝ)*i.w) := by
  have ha : (i.a:ℝ) ≤ i.h := by exact_mod_cast h.1.ha
  have hb : |(i.b:ℝ)| ≤ i.h := by
    have he : |i.b| ≤ (i.h:ℤ) := by simpa using (Int.ofNat_le.mpr h.1.hb)
    exact_mod_cast he
  have hw : 1 ≤ (i.w:ℝ) := by exact_mod_cast (show 1 ≤ i.w from h.2)
  have hx : Cap (X:ℝ[X]) 1 := by simpa using Cap.pow 1
  have hc : Cap (C (10:ℝ)) 10 := by simpa using Cap.nat 10
  rw [num,map_mul,map_mul]
  apply ((((Cap.nat i.a).mul (Cap.nat i.w)).mul hx).add (hc.mul (Cap.integer i.b))).raise
  have h₁ := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg i.w)
  have h₂ := le_mul_of_one_le_right (Nat.cast_nonneg i.h : (0:ℝ) ≤ i.h) hw
  linarith only [hb,h₁,h₂]

theorem Ready.product_cap (h : Ready Y l) : Cap (linearProduct l) (budget 11 l:ℝ) := by
  induction l with
  | nil =>
    change Cap (C ((1:ℕ):ℝ)*factors []) ((1:ℕ):ℝ)
    simpa using Cap.nat 1
  | cons i l ih =>
    rw [h.head.linearProduct_cons,budget_cons]
    push_cast
    exact h.head.num_cap.mul (ih h.tail)

theorem Ready.divisor_cap (h : Ready Y l) (m A : ℕ) :
    Cap (divisor m l) (height m A l:ℝ) := by
  have h₁ : Cap (C (10:ℝ)) 10 := by simpa using Cap.nat 10
  rw [divisor,map_mul]
  apply (((Cap.nat m).mul h.product_cap).sub (h₁.mul (Cap.nat (scale l)))).raise
  have h₂ := Nat.mul_le_mul_left 10 (h.scale_le.trans (budget_order l))
  have h₃ := Nat.mul_le_mul_right (budget 11 l)
    (show m+10 ≤ m+A+12*l.length+11 by omega)
  rw [add_mul] at h₃
  exact_mod_cast (Nat.add_le_add_left h₂ (m*budget 11 l)).trans h₃

theorem Ready.den_eq (h : Ready Y l) (hm : 0 < m) :
    divisor m l = C ((m:ℝ)*tops l)*
      den (offsetsOf (entries l)) (10*(scale l:ℝ)/(m*tops l)) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have ht : (0:ℝ) < tops l := by exact_mod_cast h.pos.1
  rw [divisor,linearProduct,den,mul_sub,← map_mul,
    mul_div_cancel₀ _ (by positivity : (m:ℝ)*tops l ≠ 0),map_mul (C (R := ℝ)) (m:ℝ),mul_assoc]

theorem Ready.eval_product (h : Ready Y l) :
    (linearProduct l).eval (10*(Y:ℝ)) = (scale l:ℝ)*(ps l).prod := by
  induction l with
  | nil =>
    change (C ((1:ℕ):ℝ)*factors []).eval _ = ((1:ℕ):ℝ)*((1:ℕ):ℝ)
    simp
  | cons i l ih =>
    rw [h.head.linearProduct_cons,h.head.factor,eval_mul,eval_mul,eval_C,eval_add,eval_X,
      eval_C,h.head.linear,ih h.tail,scale_cons,ps_cons,List.prod_cons]
    push_cast
    ring

theorem Ready.eval_divisor (h : Ready Y l) (m : ℕ) :
    (divisor m l).eval (10*(Y:ℝ)) = (scale l:ℝ)*((m:ℝ)*(ps l).prod-10) := by
  rw [divisor,eval_sub,eval_mul,eval_C,eval_C,h.eval_product]
  ring

end

end DecimalFixedPoint.PolyTail

