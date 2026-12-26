import TripleRows

/-! # A product bound for every finite family of marked prefixes -/

namespace DecimalFixedPoint.Triple

open Finset OeisA67599 Progression

variable {S : Finset ℕ} {T : ℕ → Finset ℕ} {r s m : ℕ}

private theorem one_row (ha : Marked (a m)) (hd : ∀ d ∈ T m, fits m d)
    (hr : ∀ d ∈ T m, d < (2^r)^2) :
    (T m).prod (term m) ≤ (10*a m)^(192*(2^r)^3) * row T m := by
  let F : ℕ → ℕ := fun d => if d ∈ T m then term m d else 1
  have hf (d : ℕ) : F d ∣ a m*10^(1+1*d)+1 := by
    unfold F
    split
    · rename_i h
      rw [one_mul,Nat.add_comm 1 d]
      exact term_hit (hd d h) (dvd_refl _)
    exact one_dvd _
  have hne (n : ℕ) : a m ≠ 10^n := by
    intro he
    have hp := ha.three
    rw [he] at hp
    exact (by decide : ¬ 3 ∣ 10) ((by decide : Nat.Prime 3).dvd_of_dvd_pow hp)
  have he (d : ℕ) (h : d ∈ T m) : F d = term m d := if_pos h
  have hl := Overlap.within hf hne ha.pos one_pos (s := 1) (by decide) r 0
    (T m) (fun d h => ⟨Nat.zero_le _,by simpa only [zero_add] using hr d h⟩)
  rw [prod_congr rfl he,lcm_congr rfl he,one_mul] at hl
  exact hl

/-- The square of the lcm allows one contribution from each of two
prefixes. The other two factors pay for repeats within a prefix and
for prime powers shared by three different prefixes, respectively. -/
theorem product_lcm_sq (ha : ∀ m ∈ S, Marked (a m))
    (hi : Set.InjOn a ↑S) (hd : ∀ m ∈ S, ∀ d ∈ T m, fits m d)
    (hr : ∀ m ∈ S, ∀ d ∈ T m, d < (2^r)^2)
    (hs : ∀ m ∈ S, ∀ d ∈ T m, 1+3*(d+1) < s^3) :
    (∏ m ∈ S, ∏ d ∈ T m, term m d) ≤
      (∏ m ∈ S, (10*a m)^(192*(2^r)^3)) *
      ((S.lcm (row T))^2 * ∏ i ∈ S, ∏ j ∈ S, ∏ k ∈ S, (10*a i*a j*a k)^(64*s^5)) := by
  have h1 := prod_le_prod (s := S) (fun _ _ => Nat.zero_le _)
    (fun m hm => one_row (ha m hm) (hd m hm) (hr m hm))
  rw [prod_mul_distrib] at h1
  apply h1.trans
  apply Nat.mul_le_mul_left
  have hp : 0 < S.lcm (row T) :=
    Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i h => (row_pos (hd i h)).ne')
  apply (Nat.le_of_dvd (Nat.mul_pos (pow_pos hp _)
    (prod_pos fun _ _ => prod_pos fun _ _ => prod_pos fun _ _ => mesh_pos ..))
    (row_product ha hi hd hs)).trans
  apply Nat.mul_le_mul_left
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro i hi'
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro j hj
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  exact fun k hk => mesh_le (ha i hi').pos (ha j hj).pos (ha k hk).pos s

end DecimalFixedPoint.Triple
