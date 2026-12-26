import SmoothScan
import Crossing

/-! # Concatenation and the numerical range of a smooth factorization -/

namespace DecimalFixedPoint.Smooth

open OeisA67599

variable {p e v m b : ℕ} {x y z : Data} {g : Entry} {gs : List Entry}

theorem rawPow (x y : ℕ) : Nat.pow x y = x^y := rfl

theorem rawDiv (x y : ℕ) : Nat.div x y = x / y := rfl

theorem rawMod (x y : ℕ) : Nat.mod x y = x % y := rfl

theorem identity_left (x : Data) : join blank x = x := by
  cases x
  simp [join,blank,Nat.mul_eq,Nat.add_eq]

theorem identity_right (x : Data) : join x blank = x := by
  cases x
  simp [join,blank,Nat.mul_eq,Nat.add_eq]

theorem assoc (x y z : Data) : join (join x y) z = join x (join y z) := by
  simp [join,Nat.mul_eq,Nat.add_eq,mul_assoc,add_mul,add_assoc]

/-- An optional power at each prime. All allowable exponents are included. -/
inductive Chain : List Entry → Data → Prop
  | nil : Chain [] blank
  | skip {g : Entry} {gs : List Entry} {y : Data} : Chain gs y → Chain (g::gs) y
  | take {g : Entry} {gs : List Entry} {y : Data} {e : Nat} : 1 ≤ e → e ≤ 131 → Chain gs y →
      Chain (g::gs) (join (stamp g.p e) y)

def Proper (gs : List Entry) : Prop := ∀ g ∈ gs, g.p.Prime ∧ g.p < 100

theorem proper_table : Proper table := by
  simp only [Proper,table,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  decide

theorem proper_rest (h : Proper (g::gs)) : Proper gs :=
  fun t ht => h t (List.mem_cons_of_mem _ ht)

theorem proper_head (h : Proper (g::gs)) : g.p.Prime ∧ g.p < 100 :=
  h g (List.mem_cons_self ..)

theorem widthOf_eq (hp : 0 < p) (hu : p < 100) : widthOf p = shift p := by
  simp only [widthOf,Bool.cond_eq_ite,Nat.ble_eq]
  split
  · exact (shift_digit hp (by omega)).symm
  · have h₁ := (Nat.lt_digits_length_iff (b := 10) (k := 1) (by decide) p).mpr
      (by norm_num;omega)
    have h₂ := (Nat.digits_length_le_iff (b := 10) (k := 2) (by decide) p).mpr hu
    rw [shift,show (Nat.digits 10 p).length = 2 by omega]
    rfl

theorem radix_eq (he : 1 ≤ e) (hh : e ≤ 131) : radix e = shift e := by
  by_cases h₁ : e < 100
  · have := widthOf_eq he h₁
    simpa only [radix,widthOf,Nat.ble_eq,Bool.cond_eq_ite,
      if_pos (show e ≤ 99 by omega)] using this
  have h₂ := (Nat.lt_digits_length_iff (b := 10) (k := 2) (by decide) e).mpr
    (by norm_num;omega)
  have h₃ := (Nat.digits_length_le_iff (b := 10) (k := 3) (by decide) e).mpr
    (by norm_num;omega)
  simp only [radix,Nat.ble_eq,Bool.cond_eq_ite,if_neg (show ¬e ≤ 9 by omega),
    if_neg (show ¬e ≤ 99 by omega),shift,show (Nat.digits 10 e).length = 3 by omega]
  rfl

theorem Chain.positive (h : Chain gs x) (hg : Proper gs) :
    0 < x.v ∧ x.c < x.s ∧ (x.c = 0 → x = blank) := by
  induction h with
  | nil => exact ⟨Nat.one_pos,Nat.one_pos,fun _ => rfl⟩
  | skip _ ih => exact ih (proper_rest hg)
  | @take g gs y e he hh _ ih =>
    obtain ⟨hp,hu⟩ := proper_head hg
    obtain ⟨hy,hc,_⟩ := ih (proper_rest hg)
    have hs : 0 < y.s := by omega
    simp only [join,stamp,Nat.mul_eq,Nat.add_eq,widthOf_eq hp.pos hu,radix_eq he hh]
    refine ⟨Nat.mul_pos (pow_pos hp.pos _) hy,?_,?_⟩
    · calc
        _ < (g.p*shift e+e+1)*y.s := by rw [add_mul _ 1,one_mul]; omega
        _ ≤ _ := Nat.mul_le_mul_right _ (calc
          _ ≤ (g.p+1)*shift e := by rw [add_mul,one_mul];have := lt_shift e;omega
          _ ≤ _ := Nat.mul_le_mul_right _ (lt_shift _))
    · have := Nat.mul_pos (by omega : 0 < g.p*shift e+e) hs
      omega

theorem Chain.ten (h : Chain gs x) (hg : Proper gs) : ∃ j, x.s = 10^j := by
  induction h with
  | nil => exact ⟨0,rfl⟩
  | skip _ ih => exact ih (proper_rest hg)
  | @take g gs y e he hh _ ih =>
    obtain ⟨hp,hu⟩ := proper_head hg
    obtain ⟨r,hr⟩ := ih (proper_rest hg)
    refine ⟨(Nat.digits 10 g.p).length+(Nat.digits 10 e).length+r,?_⟩
    simp only [join,stamp,Nat.mul_eq,widthOf_eq hp.pos hu,radix_eq he hh,shift,hr,pow_add]

theorem Chain.append {xs ys : List Entry} (h : Chain xs x) (k : Chain ys y) :
    Chain (xs++ys) (join x y) := by
  induction h with
  | nil => simpa only [List.nil_append,identity_left]
  | skip _ ih => exact Chain.skip ih
  | take he hh _ ih => rw [assoc]; exact Chain.take he hh ih

theorem Chain.extend (h : Chain gs x) {us : List Entry} (hs : gs.Sublist us) : Chain us x := by
  induction hs generalizing x with
  | slnil => exact h
  | cons _ _ ih => exact .skip (ih h)
  | cons_cons _ _ ih =>
    cases h with
    | skip h => exact .skip (ih h)
    | take he hh h => exact .take he hh (ih h)

theorem Chain.divides (h : Chain gs x) : x.v ∣ kernel gs := by
  induction h with
  | nil => exact one_dvd _
  | @skip g gs y _ ih =>
    rw [kernel,rawPow,List.map_cons,List.prod_cons,mul_pow]
    exact ih.trans (dvd_mul_left _ _)
  | @take g gs y e he hh _ ih =>
    rw [kernel,rawPow,List.map_cons,List.prod_cons,mul_pow]
    exact mul_dvd_mul (pow_dvd_pow g.p hh) ih

theorem Chain.width_bound (h : Chain gs x) : x.s ≤ 100000^gs.length := by
  induction h with
  | nil => exact le_rfl
  | skip _ ih =>
    apply ih.trans
    exact Nat.pow_le_pow_right (by decide) (by simp)
  | @take g gs y e he hh _ ih =>
    rw [List.length_cons,pow_succ']
    have hw : widthOf g.p ≤ 100 := by
      rw [widthOf,Bool.cond_eq_ite]
      split <;> decide
    have he' : radix e ≤ 1000 := by
      simp only [radix,Bool.cond_eq_ite]
      split_ifs <;> decide
    exact Nat.mul_le_mul (Nat.mul_le_mul hw he') ih

end DecimalFixedPoint.Smooth
