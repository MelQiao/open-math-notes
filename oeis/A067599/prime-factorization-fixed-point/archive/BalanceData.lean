import BalanceLog
import Weight
import Mathlib.Tactic.FieldSimp

/-! # Simultaneous rational approximations to decimal blocks -/

namespace DecimalFixedPoint.Balance

/-- A description of p by c p = a X + b, with X the decimal place value. -/
structure Block where
  p : ℕ
  a : ℕ
  b : ℤ
  c : ℕ
  h : ℕ

structure Fit (X : ℕ) (j : Block) : Prop where
  pos : 0 < j.p
  width : shift j.p = X
  eqn : (j.c:ℤ)*j.p = (j.a:ℤ)*X+j.b
  top : 0 < j.a
  bot : 0 < j.c
  ha : j.a ≤ j.h
  hb : j.b.natAbs ≤ j.h
  hc : j.c ≤ j.h

def Good (X : ℕ) (l : List Block) := ∀ j ∈ l, Fit X j

def tops (l : List Block) : ℕ := (l.map Block.a).prod
def bots (l : List Block) : ℕ := (l.map Block.c).prod
def cost (l : List Block) : ℕ := (l.map Block.h).prod

noncomputable section

def main (j : Block) : ℝ := (j.a:ℝ)/j.c
def changeAt (X : ℕ) (j : Block) : ℝ := (j.b:ℝ)/(j.a*X:ℝ)
def errors (X : ℕ) (l : List Block) : List ℝ := l.map (changeAt X)
def radius (X : ℕ) (l : List Block) : ℝ :=
  ((l.length:ℝ)+1)*cost l/((tops l:ℝ)*X)

variable {X : ℕ} {j : Block} {l : List Block}

theorem Good.head (h : Good X (j::l)) : Fit X j := h _ List.mem_cons_self

theorem Good.tail (h : Good X (j::l)) : Good X l :=
  fun _ hm => h _ (List.mem_cons_of_mem _ hm)

theorem Good.tops_pos (h : Good X l) : 0 < tops l := by
  induction l with
  | nil => exact Nat.one_pos
  | cons _ _ ih => exact Nat.mul_pos h.head.top (ih h.tail)

theorem Good.bots_pos (h : Good X l) : 0 < bots l := by
  induction l with
  | nil => exact Nat.one_pos
  | cons _ _ ih => exact Nat.mul_pos h.head.bot (ih h.tail)

theorem Good.le_cost (h : Good X l) : tops l ≤ cost l := by
  induction l with
  | nil => exact le_rfl
  | cons _ _ ih => exact Nat.mul_le_mul h.head.ha (ih h.tail)

theorem Good.cost_pos (h : Good X l) : 0 < cost l := h.tops_pos.trans_le h.le_cost

theorem Good.low (h : Good X l) (hj : j ∈ l) : j.h ≤ cost l := by
  induction l with
  | nil => simp at hj
  | cons a l ih =>
    change j.h ≤ a.h*cost l
    rcases List.mem_cons.mp hj with rfl|ht
    · exact Nat.le_mul_of_pos_right _ h.tail.cost_pos
    · exact (ih h.tail ht).trans (Nat.le_mul_of_pos_left _ (h.head.top.trans_le h.head.ha))

theorem Fit.bounds (h : Fit X j) (hs : j.h < X) : j.a ≤ j.c ∧ j.c ≤ 20*j.a := by
  have he := h.eqn
  have hb := h.hb
  have ht := h.top
  have hx := lt_shift j.p
  have hy := shift_le h.pos
  rw [h.width] at hx hy
  constructor
  · by_contra! hlt
    have h₀ := Nat.mul_le_mul_right X (show j.c+1 ≤ j.a from hlt)
    rw [Nat.add_mul,Nat.one_mul] at h₀
    have h₁ := Nat.mul_le_mul_left j.c hx.le
    zify at h₀ h₁
    omega
  · apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < X)
    have h₀ := Nat.mul_le_mul_left j.c hy
    rw [show j.c*(10*j.p)=10*(j.c*j.p) by ring] at h₀
    rw [Nat.mul_assoc]
    have h₁ := Nat.le_mul_of_pos_left X ht
    zify at h₀ h₁ ⊢
    omega

theorem Good.ratio (h : Good X l) (hs : cost l < X) :
    bots l ≤ 20^l.length*tops l := by
  induction l with
  | nil => exact le_rfl
  | cons j l ih =>
    have h₀ := (h.head.bounds ((h.low List.mem_cons_self).trans_lt hs)).2
    have hl : cost l ≤ cost (j::l) := Nat.le_mul_of_pos_left _ (h.head.top.trans_le h.head.ha)
    change j.c*bots l ≤ 20^(l.length+1)*(j.a*tops l)
    exact (Nat.mul_le_mul h₀ (ih h.tail (hl.trans_lt hs))).trans_eq (by ring)

theorem Fit.value (h : Fit X j) (hx : 0 < X) :
    main j*(1+changeAt X j) = (j.p:ℝ)/X := by
  have he : (j.c:ℝ)*j.p = (j.a:ℝ)*X+j.b := by exact_mod_cast h.eqn
  have ha : (0:ℝ) < j.a := by exact_mod_cast h.top
  have hc : (0:ℝ) < j.c := by exact_mod_cast h.bot
  unfold main changeAt
  field_simp
  linarith

theorem Good.product (h : Good X l) (hx : 0 < X) :
    (tops l:ℝ)*scale (errors X l) =
      (bots l:ℝ)*(l.map Block.p).prod/(X:ℝ)^l.length := by
  induction l with
  | nil => norm_num [tops,bots,errors,scale]
  | cons j l ih =>
    have he := h.head.value hx
    have hc : (0:ℝ) < j.c := by exact_mod_cast h.head.bot
    have hh : (j.a:ℝ)*(1+changeAt X j) = j.c*((j.p:ℝ)/X) := by
      unfold main at he
      field_simp at he ⊢
      linarith
    change ((j.a*tops l:ℕ):ℝ)*scale (changeAt X j::errors X l) =
        ((j.c*bots l:ℕ):ℝ)*((j.p*(l.map Block.p).prod:ℕ):ℝ)/(X:ℝ)^(l.length+1)
    rw [scale_cons,pow_succ]
    simp only [Nat.cast_mul]
    rw [mul_mul_mul_comm (j.a:ℝ),hh,ih h.tail]
    ring

theorem Good.size_bound (h : Good X l) (hx : 0 < X) :
    (tops l:ℝ)*X*size (errors X l) ≤ (l.length:ℝ)*cost l := by
  induction l with
  | nil => norm_num [errors,size]
  | cons j l ih =>
    have ha : (0:ℝ) < j.a := by exact_mod_cast h.head.top
    have hh : (j.a:ℝ)*X*|changeAt X j| ≤ j.h := by
      unfold changeAt
      rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < j.a*X),mul_div_cancel₀ _ (by positivity)]
      have h₀ := h.head.hb
      exact_mod_cast (show |j.b| ≤ (j.h:ℤ) by rw [abs_le]; constructor <;> omega)
    have hc : (j.a:ℝ) ≤ j.h := by exact_mod_cast h.head.ha
    have hl : (tops l:ℝ) ≤ cost l := by exact_mod_cast h.tail.le_cost
    change ((j.a*tops l:ℕ):ℝ)*X*size (changeAt X j::errors X l) ≤
        ((l.length+1:ℕ):ℝ)*((j.h*cost l:ℕ):ℝ)
    rw [size_cons]
    push_cast
    have h₀ := mul_le_mul hh hl (by positivity : (0:ℝ) ≤ tops l) (by positivity)
    have h₁ := mul_le_mul (ih h.tail) hc ha.le (by positivity)
    linarith only [h₀,h₁]

theorem Good.in_radius (h : Good X l) (hx : 0 < X) :
    size (errors X l) ≤ radius X l ∧ 1/(10*X:ℝ) ≤ radius X l := by
  have ht : (0:ℝ) < tops l := by exact_mod_cast h.tops_pos
  have hc : (tops l:ℝ) ≤ cost l := by exact_mod_cast h.le_cost
  unfold radius
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith [h.size_bound hx]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hc (show (0:ℝ) ≤ X by positivity),
      show (0:ℝ) ≤ l.length*cost l*X by positivity]

end

end DecimalFixedPoint.Balance
