import ClearPositive

/-! # A large decimal gap and a bound on the number of single prime factors -/

namespace DecimalFixedPoint.Clear

open OeisA67599 Progression

variable {n m q b D L K G t i : ℕ}

private theorem amgm (a b : ℕ) : 4*a*b ≤ (a+b)^2 := by
  rcases le_total a b with h | h
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith

theorem weighted (hL : 1 ≤ L) (hi : i*i ≤ (6*L+1)*i+4*L*D) (t : ℕ) :
    4*(t*i) ≤ D+(16*t^2+28*t)*L := by
  rcases le_total i (7*L) with h|h
  · nlinarith only [Nat.mul_le_mul_left t h, Nat.zero_le D, Nat.zero_le (t^2*L)]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  have hu : u*u ≤ 4*L*D := by
    nlinarith only [hi,Nat.mul_le_mul_right (7*L+u) (show 6*L+1 ≤ 7*L by omega),
      Nat.zero_le (L*u)]
  have hx : 4*(t*u) ≤ D+16*t^2*L := by
    have hs : (4*(t*u))^2 ≤ (D+16*t^2*L)^2 := by
      nlinarith only [Nat.mul_le_mul_left (16*t^2) hu, amgm D (16*t^2*L)]
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hs
  nlinarith only [hx]

theorem short_head (hm : 2 ≤ m) (hq : q.Prime) (hmax : ∀ p ∈ m.primeFactors, p < q)
    (ha : a (m*q) = m*q) (hL : 1 ≤ L)
    (hw : ∀ p ∈ m.primeFactors, let k := (Nat.digits 10 p).length
      k*k ≤ (6*L+1)*k+4*L*D)
    (ht : few (m*q) 2 = t+1)
    (hs : 384+64*(t+1)+16*(t+1)^2*L ≤ D) :
    ∃ R, m < 10^R ∧ 2*(R+L)+2 ≤ D := by
  obtain ⟨p,hp,hlt⟩ := Finset.exists_max_image m.primeFactors
    (fun x => (Nat.digits 10 x).length) (Nat.nonempty_primeFactors.mpr hm)
  let k := (Nat.digits 10 p).length
  let r := 95+16*(t+1)+t*k
  have h₀ : (Nat.digits 10 (m-10)).length ≤ r := by
    apply prefix_size hm hq hmax ha ht
    exact fun y hy => (Nat.digits_length_le_iff (b:=10) (by decide) y).mp (hlt y hy)
  have h₁ : m-10 < 10^r := (Nat.digits_length_le_iff (b:=10) (by decide) _).mp h₀
  have h₂ : 10 ≤ 10^r := Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ r by unfold r;omega)
  have h₃ : 4*(t*k) ≤ D+(16*t^2+28*t)*L :=
    weighted hL (hw p hp) t
  refine ⟨r+1,by rw [pow_succ];omega,?_⟩
  unfold r
  nlinarith only [hs,h₃,Nat.zero_le (t*L),hL]

end DecimalFixedPoint.Clear
