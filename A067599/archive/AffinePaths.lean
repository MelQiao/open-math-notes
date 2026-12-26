import AffineScan
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The seven possible shapes after removing all factors other than 2 and 5 -/

namespace DecimalFixedPoint.Affine

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " %ₙ " => Nat.mod
local infixl:70 " /ₙ " => Nat.div

variable {d H L B l m C X Y P Q x y z i j k a : ℕ}

/-- X = H + (-1)^d Y. -/
def Balance (d X H Y : ℕ) : Prop :=
  (d%2=0 ∧ X=H+Y) ∨ (d%2=1 ∧ X+Y=H)

def Solo (m C d y : ℕ) : Prop :=
  d+1 ∣ C ∧ ∃ i, y=m^(d*(C/(d+1)))*10^i

inductive Shape (l m C d : ℕ) : ℕ → ℕ → ℕ → Prop
  | low (i : ℕ) : Shape l m C d (l^C*10^i) 1 1
  | mid (y : ℕ) (h : Solo m C d y) : Shape l m C d 1 y 1
  | high (i : ℕ) : Shape l m C d 1 1 (l^(d*C)*10^i)
  | left (j : ℕ) (hj : 1 ≤ j) (hb : (d+1)*j < d*C) (hd : d ∣ j) :
      Shape l m C d (l^(C-(d+1)*j/d)) (m^j) 1
  | right (j : ℕ) (hj : 1 ≤ j) (hb : (d+1)*j < d*C) :
      Shape l m C d 1 (m^j) (l^(d*C-(d+1)*j))
  | up (i : ℕ) : Shape l m C d (l^(C+i)) 1 (m^(d*i))
  | down (i : ℕ) : Shape l m C d (m^i) 1 (l^(d*(C+i)))

theorem rawMod {x y : ℕ} : Nat.mod x y = x%y := rfl
theorem rawDiv {x y : ℕ} : Nat.div x y = x/y := rfl

theorem beq_false {x y : ℕ} (hx : x ≠ y) : Nat.beq x y = false :=
  Bool.eq_false_iff.mpr (fun h => hx (Nat.beq_eq.mp h))

theorem ble_false {x y : ℕ} (hx : y < x) : Nat.ble x y = false :=
  Bool.eq_false_iff.mpr (fun h => hx.not_ge (Nat.ble_eq.mp h))

private theorem apart_step (v k u : ℕ) :
    apart v (k+1) u = ((!Nat.beq u v) &&
      (Nat.ble u v || !Nat.beq (u %ₙ 10) 0 || apart v k (u /ₙ 10))) := rfl

private theorem apart_false {v u : ℕ} (hv : 0 < v) (h : u = v*10^i) :
    apart v k u = false := by
  subst u
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [apart_step]
    cases i with
    | zero => rw [pow_zero,mul_one,Nat.beq_refl]; rfl
    | succ i =>
      have h1 : v < v*10^i*10 := by
        have := Nat.le_mul_of_pos_right v (by positivity : 0 < 10^i)
        omega
      rw [pow_succ,← mul_assoc,ble_false h1,rawMod,Nat.mul_mod_left,
        Nat.beq_refl,rawDiv,Nat.mul_div_cancel _ (by decide),ih]
      simp

theorem unequal_false (hb : Balance d X H Y) :
    unequal (Nat.beq (d%2) 0) X H Y = false := by
  rcases hb with ⟨h,rfl⟩ | ⟨h,rfl⟩ <;> rw [unequal,h] <;> simp

private theorem geo_step (L B H : ℕ) (s : Bool) (k X Y : ℕ) :
    geometric L B H s (k+1) X Y =
      let stop := bif s then
          (bif Nat.ble L B then Nat.ble X Y else Nat.ble (H +ₙ Y) X)
        else Nat.ble H (X +ₙ Y)
      unequal s X H Y && (stop || geometric L B H s k (L *ₙ X) (B *ₙ Y)) := rfl

theorem geometric_false (hl : 0 < L) (hb : 0 < B) (hh : 0 < H)
    (he : Balance d (L^i*X) H (B^i*Y)) :
    geometric L B H (Nat.beq (d%2) 0) k X Y = false := by
  induction k generalizing i X Y with
  | zero => rfl
  | succ k ih =>
    rw [geo_step]
    cases i with
    | zero =>
      simp only [pow_zero,one_mul] at he
      rw [unequal_false he,Bool.false_and]
    | succ i =>
      have ht : Balance d (L^i*(L*X)) H (B^i*(B*Y)) := by
        rwa [← mul_assoc,← mul_assoc,← pow_succ,← pow_succ]
      simp only [Nat.mul_eq,ih ht,Bool.or_false,unequal,Bool.cond_eq_ite,Nat.beq_eq,
        Nat.ble_eq,Nat.add_eq]
      have hz := Nat.le_mul_of_pos_left H (pow_pos hl (i+1))
      rcases he with ⟨h,h'⟩ | ⟨h,h'⟩
      · rw [if_pos h,if_pos h]
        by_cases ht : L ≤ B
        · have hx : Y < X := by
            by_contra! hy
            have := Nat.mul_le_mul (Nat.pow_le_pow_left ht (i+1)) hy
            omega
          rw [if_pos ht,ble_false hx,Bool.and_false]
        rw [if_neg ht]
        rcases lt_or_ge X (H+Y) with hlt | hle
        · rw [ble_false hlt,Bool.and_false]
        have hu : X = H+Y := by
          by_contra! hn
          have ha := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne hle (Ne.symm hn))
            (pow_pos hl (i+1))
          rw [mul_add] at ha
          have := Nat.mul_le_mul_right Y (Nat.pow_le_pow_left (le_of_not_ge ht) (i+1))
          omega
        rw [hu,Nat.beq_refl]
        rfl
      · have hx := Nat.le_mul_of_pos_left X (pow_pos hl (i+1))
        have hy := Nat.le_mul_of_pos_left Y (pow_pos hb (i+1))
        rw [if_neg (by omega : ¬d%2=0),if_neg (by omega : ¬d%2=0)]
        rcases lt_or_ge (X+Y) H with hlt | hle
        · rw [ble_false hlt,Bool.and_false]
        rw [show X+Y=H by omega,Nat.beq_refl]
        rfl

private theorem mixed_step (P H Q l m C d : ℕ) (s : Bool) (k a : ℕ) :
    mixed P H Q l m C d s (k+1) a =
      let r := (d +ₙ 1) *ₙ a
      let T := d *ₙ C
      bif Nat.ble T r then true else
        let Y := H *ₙ Nat.pow m a
        unequal s P Y (Q *ₙ Nat.pow l (T -ₙ r)) &&
          (!Nat.beq (a %ₙ d) 0 ||
            unequal s (P *ₙ Nat.pow l (C -ₙ (r /ₙ d))) Y Q) &&
          mixed P H Q l m C d s k (a +ₙ 1) := rfl

private theorem mixed_false (hj : (d+1)*j < d*C) (ha : a ≤ j) (hk : j < a+k)
    (hc : Balance d P (H*m^j) (Q*l^(d*C-(d+1)*j)) ∨
      (d ∣ j ∧ Balance d (P*l^(C-(d+1)*j/d)) (H*m^j) Q)) :
    mixed P H Q l m C d (Nat.beq (d%2) 0) k a = false := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    have ht := (Nat.mul_le_mul_left (d+1) ha).trans_lt hj
    simp only [mixed_step,Nat.mul_eq,Nat.add_eq,Nat.sub_eq,Nat.pow_eq,rawDiv,rawMod,
      ble_false ht,Bool.cond_false]
    rcases ha.eq_or_lt with he | he
    · subst a
      rcases hc with hh | ⟨hd,hh⟩
      · rw [unequal_false hh,Bool.false_and,Bool.false_and]
      rw [Nat.mod_eq_zero_of_dvd hd,Nat.beq_refl,unequal_false hh]
      simp
    rw [ih (by omega) (by omega),Bool.and_false]

theorem onlyY_false (hm : 0 < m) (hh : 0 < H) (hy : Solo m C d y)
    (hb : Balance d P (H*y) Q) : onlyY P H Q m C d (Nat.beq (d%2) 0) = false := by
  obtain ⟨hd,i,h⟩ := hy
  simp only [onlyY,Nat.add_eq,Nat.mul_eq,Nat.pow_eq,rawDiv,rawMod,Nat.sub_eq,
    Nat.mod_eq_zero_of_dvd hd,Nat.beq_refl,Bool.not_true,Bool.false_or]
  apply apart_false (i:=i) (by positivity)
  rw [mul_assoc,← h]
  rcases hb with ⟨he,hb⟩ | ⟨he,hb⟩ <;>
    simp only [Bool.cond_eq_ite,Nat.beq_eq] <;> split <;> omega

private theorem small_j (h : (d+1)*j < d*C) : j < 1+C := by
  have ht : d*j < d*C := (Nat.mul_le_mul_right j (Nat.le_succ _)).trans_lt h
  have := Nat.lt_of_mul_lt_mul_left ht
  omega

theorem fixed_false (hl : 0 < l) (hm : 0 < m) (hp : 0 < P) (hh : 0 < H) (hq : 0 < Q)
    (hs : Shape l m C d x y z) (hb : Balance d (P*x) (H*y) (Q*z)) :
    fixed P H Q l m C d = false := by
  simp only [fixed,Nat.mul_eq,Nat.pow_eq,Nat.add_eq,Nat.sub_eq,rawMod]
  cases hs with
  | low i =>
    have ht : apart (P*l^C) 512 (bif Nat.beq (d%2) 0 then H+Q else H-Q) = false := by
      apply apart_false (i:=i) (by positivity)
      simp only [← mul_assoc,mul_one] at hb
      rcases hb with ⟨he,h⟩ | ⟨he,h⟩ <;>
        simp only [Bool.cond_eq_ite,Nat.beq_eq] <;> split <;> omega
    rw [ht]
    rfl
  | mid y h =>
    simp only [mul_one] at hb
    rw [onlyY_false hm hh h hb]
    simp
  | high i =>
    have ht : apart (Q*l^(d*C)) 512 (bif Nat.beq (d%2) 0 then P-H else H-P) = false := by
      apply apart_false (i:=i) (by positivity)
      simp only [← mul_assoc,mul_one] at hb
      rcases hb with ⟨he,h⟩ | ⟨he,h⟩ <;>
        simp only [Bool.cond_eq_ite,Nat.beq_eq] <;> split <;> omega
    rw [ht]
    simp
  | left j hj ht hd =>
    rw [mul_one] at hb
    have h := mixed_false (P:=P) (Q:=Q) (H:=H) (l:=l) (m:=m) ht hj (small_j ht)
      (.inr ⟨hd,hb⟩)
    rw [h]
    simp
  | right j hj ht =>
    rw [mul_one] at hb
    have h := mixed_false (P:=P) (Q:=Q) (H:=H) (l:=l) (m:=m) ht hj (small_j ht)
      (.inl hb)
    rw [h]
    simp
  | up i =>
    rw [mul_one,show P*l^(C+i) = l^i*(P*l^C) by ring,
      show Q*m^(d*i)=(m^d)^i*Q by ring] at hb
    rw [geometric_false hl (pow_pos hm _) hh hb]
    simp
  | down i =>
    rw [mul_one,mul_comm P,show Q*l^(d*(C+i))=(l^d)^i*(Q*l^(d*C)) by ring] at hb
    rw [geometric_false hm (pow_pos hl _) hh hb,Bool.and_false]

end DecimalFixedPoint.Affine
