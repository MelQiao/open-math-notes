import Mathlib.FieldTheory.Finite.Basic
import Lean.Elab.Tactic.Decide

/-!
# A verified common multiple of all periods up to a given power of two

A binary split keeps the recursion depth small for the lcm and for
the base-16 digits of the exponent.
-/

namespace DecimalFixedPoint.Span

def common : ℕ → ℕ → ℕ
  | 0, a => a+1
  | j+1, a => Nat.lcm (common j a) (common j (a + 2^j))

def width (j : ℕ) := 16^(2^j)

def calcPow (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, x, e => (x^16 * 10^e) % n
  | j+1, x, e => calcPow n j (calcPow n j x (e/width j)) (e%width j)

theorem divides {a b j : ℕ} (ha : a < b) (hb : b ≤ a+2^j) :
    b ∣ common j a := by
  induction j generalizing a with
  | zero =>
    rw [pow_zero] at hb
    rw [common,show b=a+1 by omega]
  | succ j ih =>
    rw [common]
    rw [pow_succ] at hb
    rcases lt_or_ge (a+2^j) b with h | h
    · exact dvd_trans (ih h (by omega)) (Nat.dvd_lcm_right _ _)
    · exact dvd_trans (ih ha h) (Nat.dvd_lcm_left _ _)

theorem pos (j a : ℕ) : 0 < common j a := by
  induction j generalizing a with
  | zero => exact Nat.succ_pos a
  | succ j ih => exact Nat.lcm_pos (ih _) (ih _)

theorem calcPow_eq (n j x e : ℕ) : calcPow n j x e = x^width j * 10^e % n := by
  induction j generalizing x e with
  | zero => rfl
  | succ j ih =>
    rw [calcPow,ih,ih]
    have hv := ((Nat.mod_modEq (x^width j*10^(e/width j)) n).pow (width j)).mul_right
      (10^(e%width j))
    rw [mul_pow,← pow_mul,← pow_mul,mul_assoc,← pow_add,Nat.div_add_mod'] at hv
    have he : width (j+1) = width j*width j := by
      rw [width,width,pow_succ,mul_two,pow_add]
    rw [he]
    exact hv


def safe (q h l : ℕ) : Prop :=
  ∀ f, f ∣ q → 10^(h*l) ≡ 1 [MOD f] → f = 1

theorem proveSafe (q h l j e y : ℕ) (he : e=h*l)
    (hp : calcPow q j 1 e = y) (hg : 0 < q ∧ Nat.gcd q (y+q-1) = 1) :
    safe q h l := by
  rw [calcPow_eq,one_pow,one_mul,he] at hp
  rintro f hf hm
  have hh : y ≡ 1 [MOD f] := by
    rw [← hp]
    exact ((Nat.mod_modEq _ q).of_dvd hf).trans hm
  have hh' : y+q ≡ 1 [MOD f] := by
    simpa only [add_zero] using hh.add (Nat.modEq_zero_iff_dvd.mpr hf)
  have h := Nat.dvd_gcd hf ((Nat.modEq_iff_dvd' (by have := hg.1;omega :
    1 ≤ y+q)).mp hh'.symm)
  rwa [hg.2,Nat.dvd_one] at h

theorem joinCommon (j a x y z : ℕ) (hl : common j a = x)
    (hr : common j (a+2^j) = y) (hg : Nat.lcm x y = z) :
    common (j+1) a = z := by rw [common,hl,hr,hg]

theorem joinPower (q j x e a b y z : ℕ) (he : e/width j = a ∧ e%width j = b)
    (hl : calcPow q j x a = y) (hr : calcPow q j y b = z) :
    calcPow q (j+1) x e = z := by rw [calcPow,he.1,he.2,hl,hr]

theorem together (j l p q : ℕ) (hl : common j 0 = l) (hp : safe p 930 l)
    (hq : safe q 199 l) :
    safe p 930 (common j 0) ∧ safe q 199 (common j 0) := by
  rw [hl]
  exact ⟨hp,hq⟩

open Lean Elab Tactic

def applyNums (th : Name) (xs : Array Nat) : TacticM Unit := do
  let g ← getMainGoal
  replaceMainGoal (← g.apply (mkAppN (mkConst th) (xs.map mkRawNatLit)))

def byKernel : TacticM Unit := do evalTactic (← `(tactic| decide +kernel))

private def buildCommon : Nat → Nat → Nat → TacticM Unit
  | 0, _, _ => byKernel
  | j+1, a, z => do
    if j < 14 then byKernel
    else
      let x := common j a
      let y := common j (a+2^j)
      applyNums ``joinCommon #[j,a,x,y,z]
      buildCommon j a x
      buildCommon j (a+2^j) y
      byKernel

private def buildPower (q : Nat) : Nat → Nat → Nat → Nat → TacticM Unit
  | 0, _, _, _ => byKernel
  | j+1, x, e, z => do
    if j < 13 then byKernel
    else
      let a := e/width j
      let b := e%width j
      let y := calcPow q j x a
      applyNums ``joinPower #[q,j,x,e,a,b,y,z]
      byKernel
      buildPower q j x a y
      buildPower q j y b z

def buildSafe (q h l j : Nat) : TacticM Unit := do
  let e := h*l
  let y := calcPow q j 1 e
  applyNums ``proveSafe #[q,h,l,j,e,y]
  byKernel
  buildPower q j 1 e y
  byKernel

elab "checkBoth" k:num : tactic => do
  let j := k.getNat
  let l := common j 0
  let p := (370*10^666+1)/2177
  let q := (740*10^733+1)/2391
  applyNums ``together #[j,l,p,q]
  buildCommon j 0 l
  buildSafe p 930 l (j-1)
  buildSafe q 199 l (j-1)

end DecimalFixedPoint.Span
