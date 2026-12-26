import PolyBound
import AffineGrowth

/-! # Quadratic growth after rounding the shift -/

namespace DecimalFixedPoint.PolyTail

open OeisA67599 Real

variable {l : List Block} {i j : Block} {m q k t H b : ℕ}

theorem choose (hk : k ≤ t) :
    ∃ D : ℕ, 0 < D ∧ 2*gap k t D ≤ k+1 ∧
      2*(D+2)*(k+1) ≤ 2*(t+1)+5*(k+1) := by
  obtain ⟨D,u,v,hd,he,hu,hv⟩ :=
    Affine.nearest (show 0 < k+1 by omega) (show k+1 ≤ t+1 by omega)
  refine ⟨D,hd,?_,?_⟩
  · unfold gap
    omega
  · rw [mul_assoc] at hv
    rw [mul_assoc,mul_comm (D+2),mul_add (k+1)]
    omega

theorem discrete (hk : k ≤ t) (hh : 2*H ≤ 10^b)
    (h : ∀ D : ℕ, 0 < D → 10^(k+1) ≤ (2*H)^(D+2)*10^gap k t D) :
    (k+1)^2 ≤ (2*(t+1)+5*(k+1))*b := by
  obtain ⟨D,hd,hg,he⟩ := choose hk
  have hp := (h D hd).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh (D+2)))
  rw [← pow_mul,← pow_add] at hp
  have hu : k+1 ≤ b*(D+2)+gap k t D := by
    by_contra! hl
    exact (not_lt.mpr hp) (Nat.pow_lt_pow_right (by decide) hl)
  have hv : k+1 ≤ 2*(b*(D+2)) := by omega
  rw [sq]
  apply (Nat.mul_le_mul_right (k+1) hv).trans
  rw [show 2*(b*(D+2))*(k+1) = 2*(D+2)*(k+1)*b by ring]
  exact Nat.mul_le_mul_right _ he

theorem logarithm (hk : k ≤ t) (hh : 0 < H)
    (h : ∀ D : ℕ, 0 < D → 10^(k+1) ≤ (2*H)^(D+2)*10^gap k t D) :
    ((k:ℝ)+1)^2*log 10 ≤ (2*((t:ℝ)+1)+5*(k+1))*log (2*(H:ℝ)) := by
  obtain ⟨D,hd,hg,he⟩ := choose hk
  have hp : (10:ℝ)^(k+1) ≤ (2*(H:ℝ))^(D+2)*10^gap k t D := by exact_mod_cast h D hd
  have hu := log_le_log (by positivity) hp
  rw [log_pow,log_mul (by positivity) (by positivity),log_pow,log_pow] at hu
  push_cast at hu
  have hg' : 2*(gap k t D:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast hg
  have he' : 2*((D:ℝ)+2)*(k+1) ≤ 2*((t:ℝ)+1)+5*(k+1) := by exact_mod_cast he
  have ha : 0 ≤ log 10 := log_nonneg (by norm_num)
  have hb : 0 ≤ log (2*(H:ℝ)) := log_nonneg (by exact_mod_cast (show 1 ≤ 2*H by omega))
  have hv : ((k:ℝ)+1)*log 10 ≤ 2*((D:ℝ)+2)*log (2*(H:ℝ)) := by
    linarith only [hu,mul_le_mul_of_nonneg_right hg' ha]
  have hw := mul_le_mul_of_nonneg_right he' hb
  have hx := mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (k:ℝ)+1)
  linarith only [hw,hx]

theorem Ordered.length_le (h : Ready (10^k) (i::j::l)) (hi : i.w = 1)
    (ho : Ordered m (ps (i::j::l)++[q])) : k ≤ (Nat.digits 10 q).length := by
  have he := h.head.1.width
  rw [hi,one_mul] at he
  have hk : k = (Nat.digits 10 i.p).length :=
    (Nat.pow_right_injective (by decide : 2 ≤ 10) he.symm)
  rw [hk]
  apply Uniform.shift_mono
  exact ((List.pairwise_cons.mp ho.sorted).1 q (by simp)).le

theorem quadratic (h : Ready (10^k) (i::j::l)) (hi : i.w = 1) (hb : 2*j.w+2 ≤ a m)
    (ho : Ordered m (ps (i::j::l)++[q]))
    (hf : a (m*(ps (i::j::l)).prod*q) = m*(ps (i::j::l)).prod*q) :
    ((k:ℝ)+1)^2*log 10 ≤ (2*((Nat.digits 10 q).length+1:ℝ)+5*(k+1))*
      log (2*(height m (a m) (i::j::l):ℝ)) :=
  logarithm (Ordered.length_le h hi ho) (h.height_pos m (a m))
    (fun _ hd => every_D h hi hb ho hf hd)

#print axioms quadratic

end DecimalFixedPoint.PolyTail

