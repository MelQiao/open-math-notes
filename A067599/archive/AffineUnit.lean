import AffineShapes
import Mathlib.Data.Nat.Factorization.Basic

/-! # Separating off the powers of 2 and 5 in a three-term equation -/

namespace DecimalFixedPoint.Affine

def core (n : ℕ) : ℕ := ordCompl[5] (ordCompl[2] n)
def Good (n : ℕ) : Prop := ¬2 ∣ n ∧ ¬5 ∣ n
def Axes (l m : ℕ) : Prop := (l=2 ∧ m=5) ∨ (l=5 ∧ m=2)

variable {l m d C X Y Z p q n u a b c : ℕ}

theorem core_mul (n u : ℕ) : core (n*u)=core n*core u := by
  rw [core,core,core,Nat.ordCompl_mul,Nat.ordCompl_mul]

theorem core_pow (n u : ℕ) : core (n^u)=core n^u := by
  induction u with
  | zero => simp [core]
  | succ u ih => rw [pow_succ,pow_succ,core_mul,ih]

theorem core_dvd (n : ℕ) : core n ∣ n :=
  dvd_trans (Nat.ordCompl_dvd _ _) (Nat.ordCompl_dvd _ _)

theorem core_mono (h : a ∣ b) : core a ∣ core b :=
  Nat.ordCompl_dvd_ordCompl_of_dvd (Nat.ordCompl_dvd_ordCompl_of_dvd h _) _

theorem core_pos (hn : 0 < n) : 0 < core n :=
  Nat.ordCompl_pos _ (Nat.ne_of_gt (Nat.ordCompl_pos _ hn.ne'))

theorem good_core (hn : 0 < n) : Good (core n) := by
  refine ⟨fun h => Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
    (dvd_trans h (Nat.ordCompl_dvd _ _)),?_⟩
  exact Nat.not_dvd_ordCompl (by decide : Nat.Prime 5) (Nat.ne_of_gt
    (Nat.ordCompl_pos 2 hn.ne'))

theorem core_eq (hg : Good n) : core n = n := by
  rw [core,(Nat.ordCompl_eq_self_iff_zero_or_not_dvd n Nat.prime_two).mpr (.inr hg.1),
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd n (by decide : Nat.Prime 5)).mpr (.inr hg.2)]

theorem core_ten : core 10 = 1 := by
  have h1 : ordCompl[2] 2 = 1 := by
    simpa only [pow_one] using Nat.ordCompl_self_pow (k:=1) Nat.prime_two
  have h2 : ordCompl[5] 5 = 1 := by
    simpa only [pow_one] using Nat.ordCompl_self_pow (k:=1) (by decide : Nat.Prime 5)
  rw [core,show 10=2*5 by rfl,Nat.ordCompl_mul,h1,one_mul,
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd 5 Nat.prime_two).mpr (by decide),h2]

theorem core_rep (n : ℕ) : n=core n*2^n.factorization 2*5^n.factorization 5 := by
  have h1 := Nat.ordProj_mul_ordCompl_eq_self n 2
  have h2 := Nat.ordProj_mul_ordCompl_eq_self (ordCompl[2] n) 5
  rw [Nat.factorization_ordCompl,Finsupp.erase_ne (by decide : 5 ≠ 2)] at h2
  rw [core,show ordCompl[5] (ordCompl[2] n)*2^n.factorization 2*5^n.factorization 5 =
    2^n.factorization 2*(5^n.factorization 5*(ordCompl[5] (ordCompl[2] n))) by ring,
    Nat.factorization_ordCompl,Finsupp.erase_ne (by decide : 5 ≠ 2),h2,h1]

theorem Axes.prod (h : Axes l m) : l*m=10 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

theorem Axes.prime (h : Axes l m) : l.Prime ∧ m.Prime := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

theorem Axes.expr (h : Axes l m) (n : ℕ) :
    n=core n*l^n.factorization l*m^n.factorization m := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact core_rep n
  rw [mul_right_comm]
  exact core_rep n

theorem Balance.divides (h : Balance d X Y Z) (p : ℕ) :
    (p ∣ X → p ∣ Y → p ∣ Z) ∧ (p ∣ X → p ∣ Z → p ∣ Y) ∧
    (p ∣ Y → p ∣ Z → p ∣ X) := by
  rcases h with ⟨_,h⟩|⟨_,h⟩
  · subst X
    exact ⟨fun h1 h2 => (Nat.dvd_add_iff_right h2).mpr h1,
      fun h1 h2 => (Nat.dvd_add_iff_left h2).mpr h1,fun h1 h2 => dvd_add h1 h2⟩
  subst Y
  exact ⟨fun h1 h2 => (Nat.dvd_add_iff_right h1).mpr h2,
    fun h1 h2 => dvd_add h1 h2,fun h1 h2 => (Nat.dvd_add_iff_left h2).mpr h1⟩

theorem Balance.cancel {T : ℕ} (ht : 0 < T) (h : Balance d (T*X) (T*Y) (T*Z)) :
    Balance d X Y Z := by
  unfold Balance at *
  rwa [← mul_add,← mul_add,Nat.mul_right_inj ht.ne',Nat.mul_right_inj ht.ne'] at h

def cut (X Y p : ℕ) := min (X.factorization p) (Y.factorization p)

theorem Balance.slots (hb : Balance d X Y Z) (hp : p.Prime)
    (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z) :
    let i := cut X Y p
    i ≤ X.factorization p ∧ i ≤ Y.factorization p ∧ i ≤ Z.factorization p ∧
    Separate (X.factorization p-i) (Y.factorization p-i) (Z.factorization p-i) := by
  have h (k : ℕ) := hb.divides (p^k)
  simp only [hp.pow_dvd_iff_le_factorization hx.ne',hp.pow_dvd_iff_le_factorization hy.ne',
    hp.pow_dvd_iff_le_factorization hz.ne'] at h
  let i := cut X Y p
  have ha : i ≤ X.factorization p := min_le_left _ _
  have hn : i ≤ Y.factorization p := min_le_right _ _
  have hu := (h i).1 ha hn
  refine ⟨ha,hn,hu,?_⟩
  have hh := h (i+1)
  dsimp [i,cut] at *
  constructor <;> omega

end DecimalFixedPoint.Affine
