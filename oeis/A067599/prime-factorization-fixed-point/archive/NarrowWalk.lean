import NarrowSpace
import Mathlib.Data.Nat.Prime.Factorial

/-! # An interval-filtered search keeps every real fixed point -/

namespace DecimalFixedPoint.Narrow

open DecimalFixedPoint.Uniform DecimalFixedPoint.Odd
open Tri (Jobs primeTest primeTest_iff)

variable {n N m a w p P q k j e u : ℕ} {next : Search} {l : List ℕ}
local infixl:65 " +ₙ " => Nat.add
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " %ₙ " => Nat.mod
local infixl:70 " /ₙ " => Nat.div

private theorem powers_step (N : ℕ) (next : Search) (a w p P i e t : ℕ) :
    powers N next a w p P (i+1) e t =
    let E := pad e
    let w' := w /ₙ (P *ₙ E)
    bif Nat.ble N (t *ₙ p) || Nat.ble (w' +ₙ 1) (10 *ₙ P) then .single true 1
    else .pair (bif empty t (a *ₙ E +ₙ e) w' then Jobs.single true 2
          else expand N next t (a *ₙ E +ₙ e) w' p P)
      (powers N next a w p P i (e +ₙ 1) (t *ₙ p)) := rfl

private theorem sweep_step (N : ℕ) (next : Search) (m a w k p : ℕ) :
    sweep N next m a w (k+1) p =
    bif stop N m a w p (scale p) then .single true 1 else
      .pair (sweep N next m a w k p) (sweep N next m a w k (p +ₙ Nat.pow 2 (k+1))) := rfl

private theorem possible_true (hp : p.Prime) : possible p = true := by
  by_cases h : p ≤ 47
  · have hh : ∀ z : Fin 48, primeTest z.val = true → possible z.val = true := by
      decide +kernel
    exact hh ⟨p,by omega⟩ (primeTest_iff.mpr ⟨hp,by change p < 65536^2; omega⟩)
  simp only [possible,Bool.cond_eq_ite,Nat.ble_eq,if_neg h,Nat.beq_eq]
  have hf : 614889782588491410 ∣ Nat.factorial 47 := by decide +kernel
  exact (hp.coprime_iff_not_dvd.mpr
    (fun hd => h (hp.dvd_factorial.mp (dvd_trans hd hf)))).gcd_eq_one

private theorem powers_select (hp : 0 < p) (hj : 1 ≤ j) (hj' : j ≤ e) (he : e ≤ 60)
    (hk : e < j+k) (hb : m*p^e*p < N) (hw : 10*P ≤ w/(P*shift e)) (hP : 0 < P)
    (ho : empty (m*p^e) (a*shift e+e) (w/(P*shift e)) = false)
    (ha : (powers N next a w p P k j (m*p^j)).accept = true) :
    (expand N next (m*p^e) (a*shift e+e) (w/(P*shift e)) p P).accept = true := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    have h₁ := (Nat.mul_le_mul_right p
      (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp hj'))).trans_lt hb
    have hs : shift j ≤ shift e := Nat.pow_le_pow_right (by decide) (shift_mono hj')
    have h₂ := hw.trans (Nat.div_le_div_left (Nat.mul_le_mul_left P hs)
      (Nat.mul_pos hP (lt_of_le_of_lt (Nat.zero_le j) (lt_shift j))))
    rw [powers_step,pad_eq hj (hj'.trans he)] at ha
    have h₃ : ¬(N ≤ m*p^j*p ∨ w/(P*shift j)+1 ≤ 10*P) := by omega
    simp only [Bool.cond_eq_ite,Bool.or_eq_true,Nat.ble_eq,Nat.mul_eq,Nat.add_eq,rawDiv,
      if_neg h₃,Jobs.accept,Bool.and_eq_true] at ha
    rcases hj'.eq_or_lt with rfl | hlt
    · simpa only [ho,Bool.false_eq_true,if_false] using ha.1
    apply ih (j := j+1) (by omega) hlt (by omega)
    rw [pow_succ,← mul_assoc]
    exact ha.2

private theorem sweep_select (h : Room N m a w p (shift p)) (hb : p < 10000000)
    (ho : p%2 = 1) (hu : u%2 = 1) (hl : u ≤ p) (hk : p < u+2^(k+1))
    (ha : (sweep N next m a w k u).accept = true) :
    (trial N next m a w p).accept = true := by
  induction k generalizing u with
  | zero =>
    have he : u = p := by omega
    subst u
    exact ha
  | succ k ih =>
    have hs : shift u ≤ shift p := Nat.pow_le_pow_right (by decide) (shift_mono hl)
    have h₁ := (h.weaken hl hs).stop_false
    rw [sweep_step,scale_eq (by omega : 0 < u) (by omega),h₁] at ha
    simp only [Bool.cond_false,Nat.add_eq,Nat.pow_eq,Jobs.accept,Bool.and_eq_true] at ha
    by_cases he : p < u+2^(k+1)
    · exact ih hu hl he ha.1
    apply ih _ (le_of_not_gt he) _ ha.2
    · rw [pow_succ]
      omega
    · rw [pow_succ _ (k+1)] at hk
      omega

private def Correct (n N : ℕ) (next : Search) : Prop :=
  ∀ {m a w u p q l}, State n N m a w (p::q::l) → space n (p::q::l) ∣ w → u%2 = 1 → 3 ≤ u → u ≤ p →
    (next m a w u).accept = true → False

private theorem expanded (h : State n N m a w (p::q::l))
    (hd : space n (p::q::l) ∣ w) (ih : Correct n N next)
    (ha : (expand N next (m*p^n.factorization p)
      ((a*shift p+p)*shift (n.factorization p)+n.factorization p)
      (w/(shift p*shift (n.factorization p))) p (shift p)).accept = true) : False := by
  have hp := h.head.1
  have hp' := hp.two_le
  have ht := h.lead_lt
  have hq := h.peel.head.1.eq_two_or_odd.resolve_left (by omega)
  cases l with
  | nil =>
    have hf := h.peel.finish hp' ht
    simp only [expand,Bool.cond_eq_ite] at ha
    split at ha <;> simp [Jobs.accept,hf] at ha
  | cons r l =>
    have hs : shift p ≤ shift q := Nat.pow_le_pow_right (by decide) (shift_mono ht.le)
    have hf := (h.peel.room.weaken ht.le hs).stop_false
    simp only [expand,hf,Bool.cond_false,Jobs.accept,Bool.and_eq_true] at ha
    simp only [Bool.cond_eq_ite,Nat.beq_eq,Nat.add_eq] at ha
    apply ih h.peel (rest hd) _ _ _ ha.2
    all_goals split <;> have := hp.eq_two_or_odd <;> omega

private theorem tested (h : State n N m a w (p::q::l))
    (hd : space n (p::q::l) ∣ w) (ih : Correct n N next)
    (ha : (trial N next m a w p).accept = true) : False := by
  have hp := h.head.1
  have hs := h.room.small (h.high.trans h.size)
  simp only [trial,possible_true hp,Bool.cond_true,scale_eq hp.pos hs,Nat.mul_eq,
    Nat.add_eq] at ha
  apply expanded h hd ih
  exact powers_select hp.pos le_rfl h.head.2 h.upper.2 (by have := h.upper.2;omega :
    n.factorization p < 1+60) h.e_width.1 h.e_width.2 (shift_pos p) (occupied h.peel (rest hd))
    (by rw [pow_one];exact ha)

private theorem tree_correct (n N k : ℕ) : Correct n N (tree N k) := by
  induction k with
  | zero =>
    intro m a w u p q l _ _ _ _ _ ha
    exact Bool.false_ne_true ha
  | succ k ih =>
    intro m a w u p q l h hd hu hu' hl ha
    have hs := h.room.small (h.high.trans h.size)
    have ho := h.head.1.eq_two_or_odd.resolve_left (by omega)
    apply tested h hd ih
    exact sweep_select h.room hs ho hu hl (by omega : p < u+2^(23+1)) ha

theorem all_sound (h : State n N 1 0 N (p::q::l))
    (hd : space n (p::q::l) ∣ N) (ha : (all N).accept = true) : False := by
  rw [all,Jobs.accept,Bool.and_eq_true] at ha
  have hp := h.head.1.two_le
  rcases hp.eq_or_lt with rfl | hp
  · exact tested h hd (tree_correct n N 8) ha.1
  · exact tree_correct n N 9 h hd (by decide : 3%2 = 1) le_rfl hp ha.2

end DecimalFixedPoint.Narrow
