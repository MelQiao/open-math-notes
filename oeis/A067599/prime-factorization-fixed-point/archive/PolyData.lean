import PolyScale
import BalanceData

/-! # Varying decimal widths and clearing denominators -/

namespace DecimalFixedPoint.PolyTail

open Polynomial

/-- The equation and coefficient bounds are the same as in Balance.
The new field w records the ratio of the decimal place values. -/
structure Block extends Balance.Block where
  w : ℕ

def Fit (Y : ℕ) (i : Block) : Prop :=
  Balance.Fit (i.w*Y) i.toBlock ∧ 0 < i.w

def Ready (Y : ℕ) (l : List Block) := ∀ i ∈ l, Fit Y i

def ps (l : List Block) := l.map (fun i => i.p)

def widths (l : List Block) := (l.map Block.w).prod

def cost (l : List Block) := (l.map (fun i => i.h)).prod

def scale (l : List Block) := (l.map (fun i => 10*i.c)).prod

def tops (l : List Block) := (l.map (fun i => i.a*i.w)).prod

def budget (b : ℕ) (l : List Block) : ℕ := b^l.length*cost l*widths l

def height (m A : ℕ) (l : List Block) : ℕ :=
  (m+A+12*l.length+11)*budget 11 l

variable {l : List Block} {i j : Block} {Y m A : ℕ}

@[simp] theorem ps_cons (i : Block) (l : List Block) :
    ps (i::l) = i.p::ps l := rfl

@[simp] theorem widths_cons (i : Block) (l : List Block) :
    widths (i::l) = i.w*widths l := rfl

@[simp] theorem cost_cons (i : Block) (l : List Block) :
    cost (i::l) = i.h*cost l := rfl

@[simp] theorem scale_cons (i : Block) (l : List Block) :
    scale (i::l) = 10*i.c*scale l := rfl

@[simp] theorem tops_cons (i : Block) (l : List Block) :
    tops (i::l) = i.a*i.w*tops l := rfl

@[simp] theorem budget_cons (b : ℕ) (i : Block) (l : List Block) :
    budget b (i::l) = b*i.h*i.w*budget b l := by
  simp only [budget,List.length_cons,cost_cons,widths_cons,pow_succ]
  ring

theorem Ready.head (h : Ready Y (i::l)) : Fit Y i := h _ List.mem_cons_self

theorem Ready.tail (h : Ready Y (i::l)) : Ready Y l :=
  fun s hs => h s (List.mem_cons_of_mem _ hs)

theorem Ready.pos (h : Ready Y l) :
    0 < tops l ∧ 0 < widths l ∧ 0 < scale l ∧ 0 < cost l := by
  induction l with
  | nil => decide
  | cons i l ih =>
    obtain ⟨ha,hw,hc,hh⟩ := ih h.tail
    have h₁ := h.head.1.top
    have h₂ := h.head.2
    have h₃ := h.head.1.bot
    have h₄ := h₁.trans_le h.head.1.ha
    rw [tops_cons,widths_cons,scale_cons,cost_cons]
    exact ⟨by positivity,by positivity,by positivity,by positivity⟩

theorem Ready.low (h : Ready Y l) (hi : i ∈ l) : i.h ≤ cost l := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [cost_cons]
    rcases List.mem_cons.mp hi with rfl|hi
    · exact Nat.le_mul_of_pos_right _ h.tail.pos.2.2.2
    · exact (ih h.tail hi).trans (Nat.le_mul_of_pos_left _ (h.head.1.top.trans_le h.head.1.ha))

theorem Ready.tight (h : Ready Y l) : scale l * widths l ≤ budget 10 l := by
  induction l with
  | nil => decide
  | cons i l ih =>
    rw [scale_cons,widths_cons,budget_cons,mul_mul_mul_comm]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h.head.1.hc))
      (ih h.tail)

theorem Ready.budget_pos (h : Ready Y l) : 0 < budget 11 l := by
  have hw := h.pos.2.1
  have hc := h.pos.2.2.2
  unfold budget
  positivity

theorem Ready.cost_le (h : Ready Y l) : cost l ≤ budget 11 l :=
  (Nat.le_mul_of_pos_left _ (by positivity : 0 < 11^l.length)).trans
    (Nat.le_mul_of_pos_right _ h.pos.2.1)

theorem budget_order (l : List Block) : budget 10 l ≤ budget 11 l :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (by decide : 10 ≤ 11) _))

theorem Ready.scale_le (h : Ready Y l) : scale l ≤ budget 10 l :=
  (Nat.le_mul_of_pos_right _ h.pos.2.1).trans h.tight

theorem Ready.height_pos (h : Ready Y l) (m A : ℕ) : 0 < height m A l :=
  Nat.mul_pos (by omega) h.budget_pos

theorem Ready.total (h : Ready Y l) (m A : ℕ) :
    scale l + (A+12*l.length)*budget 10 l ≤ height m A l := by
  have h₁ := h.scale_le.trans (budget_order l)
  have h₂ := Nat.mul_le_mul_left (A+12*l.length) (budget_order l)
  have h₃ := Nat.mul_le_mul_right (budget 11 l)
    (show 1+(A+12*l.length) ≤ m+A+12*l.length+11 by omega)
  rw [add_mul,one_mul] at h₃
  exact (Nat.add_le_add h₁ h₂).trans h₃

noncomputable section

def entry (i : Block) : Entry :=
  ⟨(i.a:ℝ)/i.c,(10:ℝ)*i.b/(i.a*i.w),(i.w:ℝ)⟩

def entries (l : List Block) := l.map entry

@[simp] theorem entries_cons (i : Block) (l : List Block) :
    entries (i::l) = entry i::entries l := rfl

@[simp] theorem entries_length (l : List Block) : (entries l).length = l.length :=
  List.length_map _

theorem Ready.good (h : Ready Y l) (hs : cost l < Y) : Good (entries l) := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  obtain ⟨hf,hw⟩ := h i hi
  have hs' := ((h.low hi).trans_lt hs).trans_le (Nat.le_mul_of_pos_left _ hw)
  have ha : (0:ℝ) < i.a := by exact_mod_cast hf.top
  have hc : (0:ℝ) < i.c := by exact_mod_cast hf.bot
  exact ⟨div_pos ha hc,(div_le_one hc).mpr (by exact_mod_cast (hf.bounds hs').1),
    by change (0:ℝ) < i.w;exact_mod_cast hw⟩

theorem Fit.linear (h : Fit Y i) :
    (i.a:ℝ)*i.w*((10:ℝ)*Y+(entry i).r) = 10*(i.c:ℝ)*i.p := by
  have ha : (0:ℝ) < i.a := by exact_mod_cast h.1.top
  have hw : (0:ℝ) < i.w := by exact_mod_cast h.2
  have he : (i.c:ℝ)*i.p = (i.a:ℝ)*(i.w*Y)+i.b := by exact_mod_cast h.1.eqn
  simp only [entry]
  rw [mul_add,mul_div_cancel₀ _ (by positivity : (i.a:ℝ)*i.w ≠ 0)]
  linarith only [he]

end

end DecimalFixedPoint.PolyTail

