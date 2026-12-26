import PolyJoin

/-! # Quantitative obstruction for an arbitrary last prime -/

namespace DecimalFixedPoint.PolyTail

open OeisA67599

variable {l : List Block} {i j : Block} {Y m q D r s k t : ℕ}

theorem bound (h : Ready Y (i::j::l)) (hi : i.w = 1) (hb : 2*j.w+2 ≤ a m)
    (ho : Ordered m (ps (i::j::l)++[q]))
    (hf : a (m*(ps (i::j::l)).prod*q) = m*(ps (i::j::l)).prod*q)
    (hd : 0 < D) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (he : s*(10*shift q) = r*(10*Y)^D) :
    10*Y ≤ (2*height m (a m) (i::j::l))^(D+2)*r*s := by
  let v := i::j::l
  have hh := h.height_pos m (a m)
  rcases le_or_gt Y (cost v) with hy|hy
  · have h₁ := Nat.mul_le_mul (by omega : 10 ≤ m+a m+12*v.length+11)
      (hy.trans h.cost_le)
    change 10*Y ≤ height m (a m) v at h₁
    have hp : height m (a m) v ≤ (2*height m (a m) v)^(D+2) :=
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
        (by simpa using (Nat.pow_le_pow_right (Nat.mul_pos (by decide : 0 < 2) hh)
          (show 1 ≤ D+2 by omega)))
    exact (((h₁.trans hp).trans (Nat.le_mul_of_pos_right _ hr)).trans
      (Nat.le_mul_of_pos_right _ hs))
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) ho.cofactor
  obtain ⟨ht,hw,hc,hu⟩ := h.pos
  have hx := hu.trans hy
  have ha : (0:ℝ) < m := by exact_mod_cast hm
  have ht' : (0:ℝ) < tops v := by exact_mod_cast ht
  have hw' : (0:ℝ) < widths v := by exact_mod_cast hw
  have hc' : (0:ℝ) < scale v := by exact_mod_cast hc
  have hg : (0:ℝ) < 10*(scale v:ℝ)/(m*tops v) := by positivity
  have hg' : (entry i).w = 1 := by simp [entry,hi]
  have hb' : 2*(entry j).w+2 ≤ (a m:ℝ) := by
    change 2*(j.w:ℝ)+2 ≤ (a m:ℝ)
    exact_mod_cast hb
  have hq := bound_at (i := entry i) (j := entry j) (l := entries l)
    (h.good hy) hg' hb' hg hc (mul_pos hc' hw') hd
    (show (1:ℝ) ≤ (↑(10*Y):ℝ) by exact_mod_cast (show 1 ≤ 10*Y by omega))
    hr hs (h.divisor_cap m (a m)) (h.code_cap (a m))
    (by exact_mod_cast (show 1 ≤ height m (a m) v from hh))
    (by exact_mod_cast h.total m (a m)) (mul_pos ha ht').ne' (h.den_eq hm)
    (hit h ho hf he)
  exact_mod_cast hq

def gap (k t D : ℕ) := (t+1-(k+1)*D) + ((k+1)*D-(t+1))

theorem every_D (h : Ready (10^k) (i::j::l)) (hi : i.w = 1) (hb : 2*j.w+2 ≤ a m)
    (ho : Ordered m (ps (i::j::l)++[q]))
    (hf : a (m*(ps (i::j::l)).prod*q) = m*(ps (i::j::l)).prod*q)
    (hd : 0 < D) :
    10^(k+1) ≤ (2*height m (a m) (i::j::l))^(D+2)*
      10^gap k (Nat.digits 10 q).length D := by
  let t := (Nat.digits 10 q).length
  let r := t+1-(k+1)*D
  let s := (k+1)*D-(t+1)
  have he : 10^s*(10*shift q) = 10^r*(10*10^k)^D := by
    change 10^s*(10*10^t) = _
    rw [← pow_succ',← pow_succ',← pow_mul,← pow_add,← pow_add]
    congr 1
    unfold r s
    omega
  rw [gap,pow_add 10 (t+1-(k+1)*D),← mul_assoc,pow_succ']
  exact bound h hi hb ho hf hd (one_le_pow₀ (by decide)) (one_le_pow₀ (by decide)) he

#print axioms every_D

end DecimalFixedPoint.PolyTail

