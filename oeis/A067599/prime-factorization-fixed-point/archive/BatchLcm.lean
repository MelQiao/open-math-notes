import BatchChoices
import BatchDigits

/-!
# Recovery when the middle block contains several prime powers
-/

namespace DecimalFixedPoint.Batch

variable {s : Finset ℕ} {d : ℕ → ℕ} {x R I b C G P N h T : ℕ}

theorem Walk.allowed {z : Fin h → ℕ} (hz : Walk s d G h P z) (j : Fin h) : z j ∈ s := by
  induction h generalizing P with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [Walk] at hz
    cases j using Fin.cases with
    | zero => exact (Finset.mem_filter.mp hz.1).1
    | succ j => exact ih hz.2 j

/-- Any positive common multiple controls the full product, up to the
factor lost at each step to overlaps. -/
theorem Walk.lower {z : Fin h → ℕ} {D : ℕ} (hz : Walk s d G h P z)
    (hw : Window s d x R I b C) (hb : 0 < b) (hp : 0 < P) (hD : 0 < D)
    (hP : P ∣ D) (hm : ∀ i, d (z i) ∣ D) :
    P * b^h ≤ D * G^h := by
  induction h generalizing P with
  | zero => simpa using Nat.le_of_dvd hD hP
  | succ n ih =>
    rw [Walk] at hz
    obtain ⟨hi,hg⟩ := Finset.mem_filter.mp hz.1
    have hd := hw.low _ hi
    have hl := ih hz.2 (Nat.lcm_pos hp (hb.trans_le hd)) (Nat.lcm_dvd hP (hm 0))
      (fun j => hm j.succ)
    calc
      P * b^(n+1) = P * b * b^n := by rw [pow_succ',mul_assoc]
      _ ≤ P * d (z 0) * b^n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
      _ = P.gcd (d (z 0)) * (P.lcm (d (z 0)) * b^n) := by
        rw [← Nat.gcd_mul_lcm P (d (z 0)), mul_assoc]
      _ ≤ G * (D * G^n) := Nat.mul_le_mul hg hl
      _ = D * G^(n+1) := by rw [pow_succ']; ac_rfl

theorem Walk.origin {z : Fin (h+1) → ℕ} {y : ℕ}
    (hz : Walk s d G (h+1) 1 z) (hw : Window s d x R I b C)
    (hb : 0 < b) (hg : 0 < G) (ht : 0 < T) (ha : T * G^h ≤ b^(h+1))
    (hy : ∀ i, d (z i) ∣ y + R*z i) (he : x/T = y/T) (hxy : x ≤ y) : x = y := by
  have hd (i) : d (z i) ∣ y-x := by
    apply (Nat.modEq_iff_dvd' hxy).mp
    have d₁ := Nat.modEq_zero_iff_dvd.mpr (hw.term _ (hz.allowed i))
    have d₂ := Nat.modEq_zero_iff_dvd.mpr (hy i)
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (d₁.trans d₂.symm)
  have hm := hw.low _ (hz.allowed 0)
  rw [Walk,Nat.lcm_one_left] at hz
  by_contra hne
  have hl := hz.2.lower hw hb (hb.trans_le hm) (Nat.sub_pos_of_lt (show x < y by omega))
    (hd 0) (fun j => hd j.succ)
  have ht' : T ≤ y-x := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hg h)
    exact ha.trans (by rw [pow_succ']; exact (Nat.mul_le_mul_right _ hm).trans hl)
  have hx := Nat.div_mul_le_self x T
  have hu := Nat.lt_mul_div_succ y ht
  rw [← he,mul_add,mul_one,mul_comm T (x / T)] at hu
  omega

theorem Walk.distinct {z : Fin 4 → ℕ} (hz : Walk s d G 4 1 z)
    (hw : Window s d x R I b C) (hg : G < b) : z 0 ≠ z 1 := by
  have hm := hw.low _ (hz.allowed 0)
  rw [Walk, Nat.lcm_one_left] at hz
  have hr := hz.2
  rw [Walk] at hr
  have ha : (d (z 0)).gcd (d (z 1)) ≤ G := (Finset.mem_filter.mp hr.1).2
  intro he
  rw [← he,Nat.gcd_self] at ha
  omega

/-- The suffix u fixes the origin and the set of indices of the solutions.
The digit reader sends a block of the code to the product encoded there. -/
structure Cut where
  code : ℕ → ℕ
  read : ℕ → ℕ
  start : ℕ → ℕ
  indices : ℕ → Finset ℕ

namespace Cut

variable {V B u v : ℕ} {c : Cut}

def value (c : Cut) (R u i : ℕ) := c.start u + R*i

def factor (c : Cut) (R V u i : ℕ) := c.read (c.code (c.value R u i) % V)

structure At (c : Cut) (R V I b C u : ℕ) : Prop where
  small : c.start u < R
  suffix : ∃ a < R, ∀ i ∈ c.indices u, c.value R u i * u = R * c.code (c.value R u i) + a
  window : Window (c.indices u) (c.factor R V u) (c.start u) R I b C

def label (c : Cut) (R V u : ℕ) (hv : 0 < V) : Fin V × Fin V :=
  (⟨(c.start u*u/R)%V,Nat.mod_lt _ hv⟩,⟨u%V,Nat.mod_lt _ hv⟩)

theorem At.read_factor (h : c.At R V I b C u) (hv : 0 < V) {i : ℕ}
    (hi : i ∈ c.indices u) :
    c.factor R V u i = c.read (((c.label R V u hv).1.val +
      (c.label R V u hv).2.val*i)%V) := by
  obtain ⟨a,ha,he⟩ := h.suffix
  apply congrArg c.read
  apply read_suffix (Nat.zero_le _ |>.trans_lt ha) ha (Nat.mod_lt _ hv)
    (A := c.code (c.value R u i) / V)
  rw [Nat.div_add_mod' (c.code (c.value R u i)) V]
  exact he i hi

end Cut

end DecimalFixedPoint.Batch

