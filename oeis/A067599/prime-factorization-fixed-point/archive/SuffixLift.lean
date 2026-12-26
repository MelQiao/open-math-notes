import Weight
import Mathlib.Data.Nat.ModEq

/-!
# Lifting the prefix product when extending the suffix on the left

If the suffix has place value w, integer product y and encoding k,
solve m*y = a*w + k with 0 ≤ m < w. The solution is unique when
the suffix avoids 2 and 5. The updates only need small moduli.
-/

namespace DecimalFixedPoint.SuffixLift

structure Prefix where
  m : ℕ
  a : ℕ
  deriving DecidableEq

variable {x : Prefix} {w y k s b r i p j e : ℕ}

/-- A candidate for the entire prefix before a given suffix. -/
def Fits (x : Prefix) (w y k : ℕ) : Prop :=
  x.m < w ∧ x.m*y = x.a*w + k

theorem start : Fits ⟨0,0⟩ 1 1 0 := ⟨by decide,rfl⟩

theorem unique {u : Prefix} (h : Fits x w y k) (g : Fits u w y k)
    (hc : w.Coprime y) : x = u := by
  obtain ⟨hm,ha⟩ := h
  obtain ⟨hn,hb⟩ := g
  have hc' : x.m*y ≡ u.m*y [MOD w] := by
    rw [ha,hb,mul_comm x.a,mul_comm u.a]
    exact Nat.ModEq.modulus_mul_add.trans Nat.ModEq.modulus_mul_add.symm
  have he := (hc'.cancel_right_of_coprime hc).eq_of_lt_of_lt hm hn
  rw [he,hb] at ha
  have := Nat.mul_right_cancel (show 0 < w by omega) (Nat.add_right_cancel ha)
  cases x
  cases u
  exact congrArg₂ Prefix.mk he this.symm

def digit (x : Prefix) (r s b i : ℕ) := ((r+b-x.a%s)*i)%s

def prepend (x : Prefix) (w y r s b i : ℕ) : Prefix :=
  let t := digit x r s b i
  ⟨x.m + t*w, (x.a + t*y - b)/s⟩

private theorem digit_spec (hs : 0 < s) (hr : s ∣ r) (hm : s ≤ r)
    (hi : i*y ≡ 1 [MOD r]) (hb : b < s) :
    digit x r s b i < s ∧
    b + (x.a + digit x r s b i*y - b)/s*s = x.a + digit x r s b i*y := by
  let v := r+b-x.a%s
  have hv : x.a%s + v = r+b := by
    have := Nat.mod_lt x.a hs
    unfold v
    omega
  have ht : digit x r s b i*y ≡ v [MOD s] := by
    exact ((Nat.mod_modEq (v*i) s).mul_right y).trans (by
      rw [mul_assoc]
      exact (by simpa only [mul_one] using (hi.of_dvd hr).mul_left v))
  have he : x.a + digit x r s b i*y ≡ b [MOD s] :=
    ((Nat.mod_modEq x.a s).symm.add ht).trans (by
      rw [hv]
      simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr hr).add_right b)
  let z := x.a + digit x r s b i*y
  have hz : z%s = b := Eq.trans he (Nat.mod_eq_of_lt hb)
  have h₁ := Nat.mod_add_div z s
  rw [hz] at h₁
  have h₂ : b ≤ z := by omega
  have hd := (Nat.modEq_iff_dvd' h₂).mp he.symm
  exact ⟨Nat.mod_lt _ hs,by change b+(z-b)/s*s=z;rw [Nat.div_mul_cancel hd];omega⟩

private theorem bound {m t : ℕ} (hx : m < w) (ht : t < s) :
    m + t*w < s*w := by
  have h := Nat.mul_le_mul_right w ht
  rw [Nat.succ_mul] at h
  omega

theorem prepend_spec (h : Fits x w y k) (hs : 0 < s) (hr : s ∣ r) (hm : s ≤ r)
    (hi : i*y ≡ 1 [MOD r]) (hb : b < s) :
    Fits (prepend x w y r s b i) (s*w) y (b*w+k) := by
  obtain ⟨hl,he⟩ := digit_spec (x := x) hs hr hm hi hb
  unfold Fits prepend
  dsimp only
  refine ⟨bound h.1 hl,?_⟩
  calc
    _ = (x.a+digit x r s b i*y)*w+k := by rw [add_mul,h.2];ring
    _ = _ := by
      conv => lhs;rw [← he]
      ring

def carry (x : Prefix) (p j : ℕ) := x.m%p*j%p

def increase (x : Prefix) (w y p j : ℕ) : Prefix :=
  let t := carry x p j
  ⟨(x.m+t*w)/p, x.a+t*y⟩

theorem increase_spec (h : Fits x w y k) (hp : 0 < p) (hj : p ∣ j*w+1) :
    Fits (increase x w y p j) w (p*y) k := by
  have ht : carry x p j*w ≡ x.m*(j*w) [MOD p] := by
    rw [← mul_assoc]
    exact ((Nat.mod_modEq (x.m%p*j) p).trans ((Nat.mod_modEq x.m p).mul_right j)).mul_right w
  have hd : p ∣ x.m+carry x p j*w := by
    refine Nat.modEq_zero_iff_dvd.mp ((ht.add_left x.m).trans ?_)
    rw [add_comm,← mul_add_one]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hj x.m)
  refine ⟨(Nat.div_lt_iff_lt_mul hp).mpr ?_,?_⟩
  · rw [mul_comm w]
    exact bound h.1 (Nat.mod_lt _ hp)
  · simp only [increase]
    rw [← mul_assoc,Nat.div_mul_cancel hd,add_mul,h.2]
    ring

def power (x : Prefix) (w y p j : ℕ) : ℕ → Prefix
  | 0 => x
  | a+1 => increase (power x w y p j a) w (p^a*y) p j

theorem power_spec (h : Fits x w y k) (hp : 0 < p) (hj : p ∣ j*w+1) (e : ℕ) :
    Fits (power x w y p j e) w (p^e*y) k := by
  induction e with
  | zero => simpa only [power,pow_zero,one_mul] using h
  | succ a ih =>
    rw [power,pow_succ',mul_assoc]
    exact increase_spec ih hp hj

def step (x : Prefix) (w y r s b i p j e : ℕ) : Prefix :=
  power (prepend x w y r s b i) (s*w) y p j e

/-- Recover any genuine prefix product m and its encoding a, after adding
one more block of digits b and one more power p^e to the old suffix. -/
theorem recover (h : Fits x w y k) (hs : 0 < s) (hr : s ∣ r) (hm : s ≤ r)
    (hi : i*y ≡ 1 [MOD r]) (hb : b < s) (hp : 0 < p) (hj : p ∣ j*(s*w)+1)
    (hc : (s*w).Coprime (p^e*y)) {m a : ℕ} (hl : m < s*w)
    (he : m*(p^e*y) = a*(s*w)+(b*w+k)) :
    step x w y r s b i p j e = ⟨m,a⟩ :=
  unique (power_spec (prepend_spec h hs hr hm hi hb) hp hj e) ⟨hl,he⟩ hc

end DecimalFixedPoint.SuffixLift
