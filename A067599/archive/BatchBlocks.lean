import BatchMiddle
import BatchDecode
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A fourth moment inequality for the original fixed points

For u in U, X u is a nonempty set of left parts x of solutions x*u.
Both the middle and final sections may contain repeated primes.
-/

namespace DecimalFixedPoint.Batch.Decimal

open OeisA67599 Tail DecimalFixedPoint.Odd

variable {u x R I b C G T B N : ℕ} {H : Shape} {X : ℕ → Finset ℕ}

/-- A set of solutions with the given suffix product and middle shape. -/
structure Fiber (X : ℕ → Finset ℕ) (H : Shape) (R I b C u : ℕ) : Prop where
  live : (X u).Nonempty
  unit : R.Coprime u
  fits : ∀ x ∈ X u, x < I*R ∧ ∃ l t r, Split (x*u) x u l t r ∧
    space (x*u) r = R ∧ shape (x*u) t = H ∧
    b ≤ value (x*u) t ∧ value (x*u) t ≤ C ∧ (value (x*u) t).Coprime R

private def first (s : Finset ℕ) := if h : s.Nonempty then s.min' h else 0

private def cut (X : ℕ → Finset ℕ) (H : Shape) (R : ℕ) : Cut where
  code := a
  read := decode H
  start u := first (X u) % R
  indices u := (X u).image (· / R)

private theorem Fiber.eqn (f : Fiber X H R I b C u) (hx : x ∈ X u) :
    x*u = R * a x + a u ∧ a u < R ∧
    b ≤ (decode H (a x % size H)) ∧ decode H (a x % size H) ≤ C ∧
    (decode H (a x % size H)).Coprime R ∧ decode H (a x % size H) ∣ x := by
  obtain ⟨_,l,t,r,hs,hr,ht,hl,hh,hc⟩ := f.fits x hx
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hs.readout
  rw [hr] at h₁ h₂
  rw [←ht,size_shape,h₃]
  exact ⟨h₁,h₂,hl,hh,hc,h₄⟩

private theorem Fiber.recover_x (f : Fiber X H R I b C u) (hx : x ∈ X u) :
    (cut X H R).value R u (x/R) = x := by
  have hm : first (X u) ∈ X u := by rw [first,dif_pos f.live]; exact Finset.min'_mem _ _
  have he : first (X u)*u ≡ x*u [MOD R] := by
    rw [(f.eqn hm).1,(f.eqn hx).1]
    simp [Nat.ModEq]
  have h₀ : first (X u) % R = x % R := Nat.ModEq.cancel_right_of_coprime f.unit he
  change first (X u) % R + R * (x/R) = x
  rw [h₀, Nat.mod_add_div]

private theorem Fiber.cut_at (f : Fiber X H R I b C u) (hR : 0 < R) :
    (cut X H R).At R (size H) I b C u := by
  let c := cut X H R
  obtain ⟨y,hy⟩ := f.live
  refine ⟨Nat.mod_lt _ hR,⟨a u,(f.eqn hy).2.1,?_⟩,?_⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    rw [f.recover_x hx]
    exact (f.eqn hx).1
  have he (i : ℕ) (hi : i ∈ c.indices u) :
      i < I ∧ b ≤ c.factor R (size H) u i ∧ c.factor R (size H) u i ≤ C ∧
        (c.factor R (size H) u i).Coprime R ∧ c.factor R (size H) u i ∣ c.value R u i := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    unfold Cut.factor
    rw [show c.value R u (x/R) = x from f.recover_x hx]
    exact ⟨(Nat.div_lt_iff_lt_mul hR).mpr (f.fits _ hx).1,(f.eqn hx).2.2⟩
  exact ⟨fun i hi => (he i hi).1,fun i hi => (he i hi).2.1,
    fun i hi => (he i hi).2.2.1,fun i hi => (he i hi).2.2.2.1,
    fun i hi => (he i hi).2.2.2.2⟩

theorem block_solutions (U : Finset ℕ)
    (hf : ∀ u ∈ U, Fiber X H R I b C u)
    (hR : 0 < R) (hV : 0 < size H) (hc : 0 < C) (hg : 0 < G) (hb : G < b)
    (ht : 0 < T) (hs : T * G^3 ≤ b^4) (hr : R ≤ B*T)
    (hn : ∀ p : ℕ, 0 < p → p ≤ C^4 → p.divisors.card ≤ N) :
    (∑ u ∈ U, ((X u).card - loss I G N)^4) ≤ (size H)^2 * (I^4 * B) := by
  have h := Cut.fourth U (fun u hu => (hf u hu).cut_at hR) hV hc hg hb ht hs hr hn
  refine le_trans (Finset.sum_le_sum ?_) h
  intro u hu
  have he : ((cut X H R).indices u).card = (X u).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    have h₁ := (hf u hu).recover_x hx
    have h₂ := (hf u hu).recover_x hy
    change x/R = y/R at he
    rw [he] at h₁
    exact h₁.symm.trans h₂
  rw [he]

private theorem fourth_sum (U : Finset ℕ) (f : ℕ → ℕ) :
    (∑ u ∈ U, f u)^4 ≤ U.card^3 * ∑ u ∈ U, f u^4 := by
  have cs (g : ℕ → ℕ) : (∑ u ∈ U, g u)^2 ≤ U.card * ∑ u ∈ U, g u^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => 1) g
  have he : (∑ u ∈ U, f u ^ 2) ^ 2 ≤ U.card * ∑ u ∈ U, f u ^ 4 := by
    have hp (v : ℕ) : (v^2)^2 = v^4 := by ring
    exact (cs (fun u => f u^2)).trans (Nat.mul_le_mul_left _
      (Finset.sum_le_sum (fun u _ => (hp (f u)).le)))
  calc
    _ = ((∑ u ∈ U, f u)^2)^2 := by rw [←pow_mul]
    _ ≤ (U.card * ∑ u ∈ U, f u^2)^2 := Nat.pow_le_pow_left (cs f) _
    _ = U.card^2 * (∑ u ∈ U, f u^2)^2 := mul_pow ..
    _ ≤ U.card^2 * (U.card * ∑ u ∈ U, f u^4) := Nat.mul_le_mul_left _ he
    _ = _ := by ring

/-- A finite estimate for the total count. The subtraction is in ℕ. -/
theorem total (U : Finset ℕ)
    (hf : ∀ u ∈ U, Fiber X H R I b C u)
    (hR : 0 < R) (hV : 0 < size H) (hc : 0 < C) (hg : 0 < G) (hb : G < b)
    (ht : 0 < T) (hs : T * G^3 ≤ b^4) (hr : R ≤ B*T)
    (hn : ∀ p : ℕ, 0 < p → p ≤ C^4 → p.divisors.card ≤ N) :
    ((∑ u ∈ U, (X u).card) - U.card * loss I G N)^4 ≤
      U.card^3 * ((size H)^2 * (I^4 * B)) := by
  have hl : (∑ u ∈ U, (X u).card) - U.card * loss I G N ≤
      ∑ u ∈ U, ((X u).card - loss I G N) := by
    apply Nat.sub_le_iff_le_add.mpr
    have aux : (∑ u ∈ U, (X u).card) ≤
        ∑ u ∈ U, ((X u).card - loss I G N + loss I G N) :=
      Finset.sum_le_sum (fun _ _ => by omega)
    simpa [Finset.sum_add_distrib] using aux
  exact (Nat.pow_le_pow_left hl 4).trans ((fourth_sum U _).trans
    (Nat.mul_le_mul_left _ (block_solutions U hf hR hV hc hg hb ht hs hr hn)))

#print axioms block_solutions
#print axioms total

end DecimalFixedPoint.Batch.Decimal

