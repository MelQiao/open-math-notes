import TriScan

/-!
# Linear tests for a three-prime factorization ending in a power

When the first factor has exponent one, solve for that prime.
When the middle factor has exponent one, try its five possible
decimal widths and solve for it. Only a divisibility test is needed.
-/

namespace DecimalFixedPoint.ThreeEnd
open Tri

def pad (e : ℕ) := if e < 10 then 10 else 100

def noRoot (lead : Bool) (x e q w : ℕ) : Bool :=
  let t := scale q * pad w
  let z := q*pad w+w
  if lead then
    let b := x^e*q^w-10*scale x*pad e*t
    decide (¬b ∣ ((scale x+x)*pad e+e)*t+z)
  else
    let b := x^e*q^w-10*t
    [10,100,1000,10000,100000].all fun R =>
      decide (¬b ∣ ((x*pad e+e)*10*R+1)*t+z)

private def rangeJobs (f : ℕ → Jobs) : ℕ → Jobs
  | 0 => .single true 1
  | n+1 => .pair (f (n+1)) (rangeJobs f n)

private def walk (stop : ℕ → Bool) (f : ℕ → Jobs) : ℕ → ℕ → Jobs
  | 0, a => if stop a then .single true 1 else f a
  | k+1, a =>
    if stop a then .single true 1
    else .pair (walk stop f k a) (walk stop f k (a+2^k))

private def top (e w : ℕ) := 2000*pad e*pad w

def branches (lead : Bool) : Jobs :=
  rangeJobs (fun w => rangeJobs (fun e =>
    if (lead = true ∧ 3 ≤ w ∧ e ≤ 14) ∨ (lead = false ∧ 2 ≤ w ∧ 2 ≤ e) then
      walk (fun x => decide ((w = 2 ∧ 2 < x) ∨
          top e w < x^(e-1)*(max 5 (x+1))^(w-1))) (fun x =>
        walk (fun q => decide (top e w < x^(e-1)*q^(w-1))) (fun q =>
          .single (decide (q%2 ≠ 1) || noRoot lead x e q w) 1)
          17 (max 5 (x+1))) 9 (if lead then 3 else 2)
    else .single true 1) 21) 10

private theorem pick {f : ℕ → Jobs} {x n : ℕ} (h : (rangeJobs f n).accept = true)
    (hx : 1 ≤ x) (hxn : x ≤ n) : (f x).accept = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rangeJobs,Jobs.accept,Bool.and_eq_true] at h
    rcases hxn.eq_or_lt with he | he
    · subst x
      exact h.1
    · exact ih h.2 (by omega)

private theorem follow {stop : ℕ → Bool} {f : ℕ → Jobs} {x k a : ℕ}
    (h : (walk stop f k a).accept = true) (ha : a ≤ x) (hb : x < a+2^k)
    (hc : ∀ z ≤ x, stop z ≠ true) : (f x).accept = true := by
  induction k generalizing a with
  | zero =>
    have he : x = a := by omega
    subst x
    rwa [walk,if_neg (hc _ le_rfl)] at h
  | succ k ih =>
    rw [walk,if_neg (hc _ ha),Jobs.accept,Bool.and_eq_true] at h
    rw [pow_succ] at hb
    rcases lt_or_ge x (a+2^k) with hx | hx
    · exact ih h.1 ha hx
    · exact ih h.2 hx (by omega)

theorem excludes {lead : Bool} {x e q w : ℕ} (h : (branches lead).accept = true)
    (hx : (if lead then 3 else 2) ≤ x) (hx' : x ≤ 447)
    (hq : 5 ≤ q) (hqx : x < q) (hql : q < 100000) (ho : q%2 = 1)
    (he : 1 ≤ e) (he' : e ≤ 21) (hw : 2 ≤ w) (hw' : w ≤ 10)
    (hcase : (lead = true ∧ 3 ≤ w ∧ e ≤ 14) ∨ (lead = false ∧ 2 ≤ w ∧ 2 ≤ e))
    (h2 : w = 2 → x = 2) (hm : x^(e-1)*q^(w-1) ≤ 2000*pad e*pad w) :
    noRoot lead x e q w = true := by
  have h₁ := pick h (show 1 ≤ w by omega) hw'
  have h₂ := pick h₁ he he'
  rw [if_pos hcase] at h₂
  have h₃ := follow h₂ hx (by omega) (by
    intro z hz
    rw [ne_eq,decide_eq_true_eq]
    rintro (⟨h,h'⟩ | h)
    · have := h2 h
      omega
    exact h.not_ge ((Nat.mul_le_mul (Nat.pow_le_pow_left hz _)
      (Nat.pow_le_pow_left (show max 5 (z+1) ≤ q by omega) _)).trans hm))
  have h₄ := follow h₃ (show max 5 (x+1) ≤ q by omega) (by omega) (by
    intro z hz
    rw [ne_eq,decide_eq_true_eq]
    exact fun h => h.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz _)).trans hm))
  simpa only [Jobs.accept,ho,ne_eq,not_true_eq_false,decide_false,Bool.false_or] using h₄

end DecimalFixedPoint.ThreeEnd
