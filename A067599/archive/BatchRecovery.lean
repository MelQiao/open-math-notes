import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting solutions sharing one end of a decimal expansion

Each row uses a different prime dividing the corresponding term of an
arithmetic progression. The residues recover the origin of the progression
inside a sufficiently short interval. Two rows then recover the common
factor, since the other side of the equation is a known function plus
a constant independent of the row.
-/

namespace DecimalFixedPoint.Batch

variable {h d k b : ℕ} {f : ℕ → ℕ}

/-- The columns of an ordered tuple. The shared additive constant is omitted. -/
@[ext] structure Rows (h : ℕ) where
  start : ℕ
  shared : ℕ
  idx : Fin h → ℕ
  prime : Fin h → ℕ

def Rows.value (x : Rows h) (j : Fin h) := x.start + d * x.idx j

/-- The step, the scale on the code, and a lower bound on all primes. -/
structure Fits (f : ℕ → ℕ) (d k b : ℕ) (x : Rows h) : Prop where
  indices : Function.Injective x.idx
  distinct : Function.Injective x.prime
  prime : ∀ j, (x.prime j).Prime
  large : ∀ j, b ≤ x.prime j
  divides : ∀ j, x.prime j ∣ x.value (d := d) j
  code : ∃ c, ∀ j, x.value (d := d) j * x.shared = k * f (x.value (d := d) j) + c

theorem short_block {a z m t : ℕ} (ht : 0 < t) (hm : t ≤ m)
    (hs : a / t = z / t) (hd : a ≡ z [MOD m]) (haz : a ≤ z) : a = z := by
  by_contra hne
  have hx := Nat.le_of_dvd (Nat.sub_pos_of_lt (show a < z by omega))
    ((Nat.modEq_iff_dvd' haz).mp hd)
  have hz := Nat.lt_mul_div_succ z ht
  rw [← hs, mul_add, mul_one, mul_comm t (a / t)] at hz
  have ha := Nat.div_mul_le_self a t
  omega

theorem origin {x y : Rows h} (hx : Fits f d k b x) (hy : Fits f d k b y)
    (hb : 0 < b) (hi : x.idx = y.idx) (hp : x.prime = y.prime)
    (hs : x.start / b^h = y.start / b^h) : x.start = y.start := by
  have hc : x.start ≡ y.start [MOD ∏ j, x.prime j] := by
    have co : (Finset.univ : Finset (Fin h)).toList.Pairwise
        (Function.onFun Nat.Coprime x.prime) := by
      refine Finset.univ.nodup_toList.pairwise_of_forall_ne ?_
      exact fun a _ z _ haz => (Nat.coprime_primes (hx.prime a) (hx.prime z)).mpr
        (hx.distinct.ne haz)
    have he := (Nat.modEq_list_map_prod_iff (a := x.start) (b := y.start) co).mpr
    rw [← List.prod_toFinset _ Finset.univ.nodup_toList, Finset.toList_toFinset] at he
    apply he
    intro j _
    have h₁ := Nat.modEq_zero_iff_dvd.mpr (hx.divides j)
    have h₂ := Nat.modEq_zero_iff_dvd.mpr (hy.divides j)
    unfold Rows.value at h₁ h₂
    rw [← hi, ← hp] at h₂
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (h₁.trans h₂.symm)
  have hm : b^h ≤ ∏ j, x.prime j := by
    simpa using (Finset.prod_le_prod (s := (Finset.univ : Finset (Fin h)))
      (f := fun _ => b) (g := x.prime) (fun _ _ => Nat.zero_le _)
      (fun j _ => hx.large j))
  rcases le_total x.start y.start with hxy|hyx
  · exact short_block (pow_pos hb h) hm hs hc hxy
  · exact (short_block (pow_pos hb h) hm hs.symm hc.symm hyx).symm

theorem shared_factor {v w a z c e u t : ℕ} (hv : v ≠ w)
    (h₁ : v * a = u + c) (h₂ : w * a = t + c)
    (h₃ : v * z = u + e) (h₄ : w * z = t + e) : a = z := by
  have hm : (v : ℤ) ≠ w := by exact_mod_cast hv
  have ht : ((v : ℤ) - w) * (a - z : ℤ) = 0 := by
    have h₅ : (v : ℤ) * a = u + (c : ℤ) := by exact_mod_cast h₁
    have h₆ : (w : ℤ) * a = t + (c : ℤ) := by exact_mod_cast h₂
    have h₇ : (v : ℤ) * z = u + (e : ℤ) := by exact_mod_cast h₃
    have h₈ : (w : ℤ) * z = t + (e : ℤ) := by exact_mod_cast h₄
    linear_combination h₅ - h₆ - h₇ + h₈
  exact_mod_cast (sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr hm)))

theorem recover {x y : Rows h} (hh : 2 ≤ h) (hd : 0 < d) (hb : 0 < b)
    (hx : Fits f d k b x) (hy : Fits f d k b y)
    (hi : x.idx = y.idx) (hp : x.prime = y.prime)
    (hs : x.start / b^h = y.start / b^h) : x = y := by
  have h0 := origin hx hy hb hi hp hs
  have he (j : Fin h) : y.value (d := d) j = x.value (d := d) j := by
    simp only [Rows.value, h0, hi]
  obtain ⟨c,hc⟩ := hx.code
  obtain ⟨e,ht⟩ := hy.code
  simp only [he] at ht
  let j : Fin h := ⟨0,by omega⟩
  let l : Fin h := ⟨1,by omega⟩
  have hn : x.value (d := d) j ≠ x.value (d := d) l := by
    intro heq
    have h' := hx.indices (Nat.mul_left_cancel hd (Nat.add_left_cancel heq))
    exact (show j ≠ l from fun hj => Nat.zero_ne_one (congrArg Fin.val hj)) h'
  exact Rows.ext h0 (shared_factor hn (hc j) (hc l) (ht j) (ht l)) hi hp


/-- The number of ordered tuples is at most the number of possible tags
times the number of index vectors times the number of possible intervals
for the origin. The tag and indices need only determine the primes. -/
theorem count {τ : Type*} [Fintype τ] {I B : ℕ} (s : Finset (Rows h))
    (hh : 2 ≤ h) (hd : 0 < d) (hb : 0 < b)
    (hs : ∀ x ∈ s, Fits f d k b x)
    (hi : ∀ x ∈ s, ∀ j, x.idx j < I)
    (hl : ∀ x ∈ s, x.start < B*b^h)
    (tag : s → τ)
    (hr : ∀ x y : s, tag x = tag y → x.val.idx = y.val.idx → x.val.prime = y.val.prime) :
    s.card ≤ Fintype.card τ * (I^h * B) := by
  classical
  let enc : s → τ × (Fin h → Fin I) × Fin B := fun x =>
    (tag x, (fun j => ⟨x.val.idx j,hi x.val x.property j⟩),
      ⟨x.val.start / b^h,(Nat.div_lt_iff_lt_mul (pow_pos hb h)).mpr (hl x.val x.property)⟩)
  have hinj : Function.Injective enc := by
    intro x y he
    have et : tag x = tag y := congrArg Prod.fst he
    have ei : x.val.idx = y.val.idx := funext fun j =>
      congrArg (fun u => ((u.2.1 j) : Fin I).val) he
    have eb : x.val.start / b^h = y.val.start / b^h :=
      congrArg (fun u => (u.2.2 : Fin B).val) he
    exact Subtype.ext (recover hh hd hb (hs x.val x.property) (hs y.val y.property)
      ei (hr x y et ei) eb)
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin] using Fintype.card_le_of_injective enc hinj

#print axioms recover
#print axioms count

end DecimalFixedPoint.Batch
