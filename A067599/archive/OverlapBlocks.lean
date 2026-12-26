import OverlapGrid
import OverlapMerge

/-! # Four subdivisions bound the overlap of an entire block of terms -/

namespace DecimalFixedPoint.Overlap

variable {A D h s i j u w : ℕ} {F : ℕ → ℕ}

private theorem common (hd : ∀ n, F n ∣ A*10^(D+h*n)+1)
    (ha : ∀ r : ℕ, A ≠ 10^r) (hp : 0 < h) (hs : h ≤ 3*s^2)
    (hi : u ≤ i) (hij : i < j) (hj : j < u+w^2) :
    Nat.gcd (F i) (F j) ∣ mesh A (s*w) := by
  let g := Nat.gcd (F i) (F j)
  have hx : g ∣ A*10^(D+h*i)+1 := dvd_trans (Nat.gcd_dvd_left ..) (hd i)
  have hy : g ∣ A*10^(D+h*j)+1 := dvd_trans (Nat.gcd_dvd_right ..) (hd j)
  have hc := (Nat.modEq_zero_iff_dvd.mpr hx).mul_right (10^(h*(j-i)))
  rw [add_mul, one_mul, zero_mul, mul_assoc, ← pow_add, add_assoc, ← Nat.mul_add,
    Nat.add_sub_of_le hij.le] at hc
  have hh := Nat.ModEq.add_left_cancel' _ (hc.trans (Nat.modEq_zero_iff_dvd.mpr hy).symm)
  apply mesh_dvd hx ha hh (Nat.mul_pos hp (Nat.sub_pos_of_lt hij))
  rw [mul_pow, ← mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_left (by omega : j-i<w^2) hp).trans_le
    (Nat.mul_le_mul_right _ hs)

private theorem four (hp : ∀ i, 0 < F i) (a K : ℕ) (hk : 0 < K)
    (hs : ∀ v, Within F v (v+w) a)
    (hg : ∀ i j, u ≤ i → i < j → j < u+4*w → Nat.gcd (F i) (F j) ∣ K) :
    Within F u (u+4*w) (a^4*K^3) := by
  have hl := (hs u).join (hs (u+w)) hp hk
    (fun i j hi hij hj => hg i j hi hij (by omega))
  have hr := (hs (u+w+w)).join (hs (u+w+w+w)) hp hk
    (fun i j hi hij hj => hg i j (by omega) hij (by omega))
  rw [show u+4*w=u+w+w+w+w by omega, show a^4*K^3=(a*a*K)*(a*a*K)*K by ring]
  exact hl.join hr hp hk (fun i j hi hij hj => hg i j hi hij (by omega))

theorem within (hd : ∀ n, F n ∣ A*10^(D+h*n)+1)
    (ha : ∀ r : ℕ, A ≠ 10^r) (hA : 0 < A) (hp : 0 < h) (hs : h ≤ 3*s^2)
    (r u : ℕ) : Within F u (u+(2^r)^2) ((10*A)^(192*(s*2^r)^3)) := by
  have hF (i : ℕ) : 0 < F i := Nat.pos_of_dvd_of_pos (hd i) (by positivity)
  induction r generalizing u with
  | zero =>
    rw [pow_zero,one_pow]
    intro S hS
    exact (one F u S hS).trans (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (by positivity)))
  | succ r ih =>
    have he : (2^(r+1))^2 = 4*(2^r)^2 := by rw [pow_succ]; ring
    have hc : ∀ i j, u ≤ i → i < j → j < u+4*(2^r)^2 →
        Nat.gcd (F i) (F j) ∣ mesh A (s*2^(r+1)) :=
      fun _ _ hi hij hj => common hd ha hp hs hi hij (by rwa [he])
    have hb := four hF _ _ (mesh_pos ..) ih hc
    rw [he]
    intro S hS
    apply (hb S hS).trans
    apply Nat.mul_le_mul_right
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (mesh_le hA (s*2^(r+1))) 3)).trans
    rw [← pow_mul,← pow_mul,← pow_add]
    apply le_of_eq
    congr 1
    rw [pow_succ]
    ring

end DecimalFixedPoint.Overlap
