import CubicLocal
import PolyBound

/-! # Choosing a prime from the last digit of the prefix and the width of the gap -/

namespace DecimalFixedPoint.Cubic

open OeisA67599

variable {m A g p q r s : ℕ}

theorem end_block (hm : 2 ≤ m) :
    ∃ u e : ℕ, 2 ≤ u ∧ 1 ≤ e ∧ a m = u * shift e + e := by
  let l := m.primeFactorsList.dedup
  have hne : l ≠ [] := by
    obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpm,by omega⟩
    exact List.ne_nil_of_mem (List.mem_dedup.mpr
      (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hmem))
  let t := l.getLast hne
  have hd : m.primeFactorsList.dedup = l.dropLast ++ [t] :=
    (List.dropLast_append_getLast hne).symm
  have ht : t ∈ m.primeFactors := Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr
    (List.mem_dedup.mp (List.getLast_mem hne))
  refine ⟨Tail.code m l.dropLast * shift t + t, m.factorization t,
    (Nat.prime_of_mem_primeFactors ht).two_le.trans (Nat.le_add_left _ _),exponent_pos hm ht,?_⟩
  simp only [a, if_neg (not_lt.mpr hm), hd, Nat.primeFactorsList_count_eq,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

theorem no_zero_run (hm : 2 ≤ m) (hl : a m < 2*10^g+2) : ¬ 10^g ∣ a m := by
  obtain ⟨u,e,hu,he,ha⟩ := end_block hm
  rw [ha] at hl ⊢
  intro hd
  rcases le_or_gt (Nat.digits 10 e).length g with hy|hy
  · have hs : shift e ∣ 10^g := Nat.pow_dvd_pow 10 hy
    have hx := (Nat.dvd_add_right (dvd_mul_left (shift e) u)).mp (hs.trans hd)
    exact (lt_shift e).not_ge (Nat.le_of_dvd he hx)
  · have hs : 10^g < shift e := Nat.pow_lt_pow_right (by decide : 1 < 10) hy
    have := Nat.mul_le_mul_right (shift e) hu
    omega

private theorem one_side [Fact p.Prime] (hw : 0 < q)
    (h : padicNorm p (A:ℚ) ≤ padicNorm p (q:ℚ)) : ¬p ∣ ((A:ℚ)/q).den := by
  have hu : padicNorm p ((A:ℚ)/q) ≤ 1 := by
    rw [padicNorm.div,div_le_iff₀ (norm_pos (by exact_mod_cast hw.ne' : (q:ℚ) ≠ 0)),one_mul]
    exact h
  exact (padicNorm.nat_eq_one_iff _).mp (norm_den hu)

theorem choose (h : ¬10^g ∣ A) :
    ∃ p : ℕ, (p = 2 ∨ p = 5) ∧ padicNorm p (↑(10^g:ℕ)) < padicNorm p A := by
  by_contra! ht
  let w := 10^g
  let t : ℚ := A/w
  have hw : 0 < w := by unfold w;positivity
  have h₂ : Nat.Coprime 2 t.den := Nat.prime_two.coprime_iff_not_dvd.mpr
    (one_side hw (ht 2 (.inl rfl)))
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h₅ : Nat.Coprime 5 t.den := Nat.prime_five.coprime_iff_not_dvd.mpr
    (one_side hw (ht 5 (.inr rfl)))
  have hc : Nat.Coprime w t.den := (h₂.mul_left h₅).pow_left g
  have he : (t.num:ℚ)*w = (A:ℚ)*t.den := (div_eq_div_iff
    (by exact_mod_cast t.den_nz : (t.den:ℚ) ≠ 0)
    (by exact_mod_cast hw.ne' : (w:ℚ) ≠ 0)).mp t.num_div_den
  have he' : t.num*(w:ℤ) = (A:ℤ)*t.den := by exact_mod_cast he
  apply h
  apply hc.dvd_of_dvd_mul_right
  rw [← Int.natCast_dvd_natCast,Int.natCast_mul,← he']
  exact dvd_mul_left _ _

theorem width_dvd (hrs : r ≤ s) : shift r ∣ shift s := by
  have he := (Nat.digits_length_le_iff (b := 10) (by decide) r).mpr
    (hrs.trans_lt (lt_shift s))
  exact Nat.pow_dvd_pow 10 he

theorem last_unit (ht : p ∣ 10) (hp : p.Prime) (he : a (m*q) = m*q)
    (ho : PolyTail.Ordered m [q]) : ¬p ∣ m*q := by
  intro hd
  rw [← he,ho.step] at hd
  exact hp.not_dvd_one ((Nat.dvd_add_right (ht.trans (dvd_mul_left _ _))).mp hd)

theorem norm_of_dvd [Fact p.Prime] (h : r ∣ s) :
    padicNorm p s ≤ padicNorm p r := by
  obtain ⟨t,rfl⟩ := h
  rw [Nat.cast_mul,padicNorm.mul]
  exact mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_nat _)

theorem reject {Y W : ℕ} {a₁ a₂ a₃ u v w : ℚ}
    (ho : PolyTail.Ordered m [r,s,q]) (hf : a (m*(r*s)*q) = m*(r*s)*q)
    (hw : shift s = W*Y) (hw' : W = 10^g) (hb : a m < 2*W+2)
    (ha₁ : a₁+u = r) (ha₂ : a₂+v = s) (ha₃ : a₃+w = q)
    (he : Match m ((a m:ℚ)*(10*Y)) ((W:ℚ)*(10*Y)) (10*shift q) a₁ a₂ a₃ u v w) :
    False := by
  rw [hw'] at hb
  obtain ⟨p,hp,hn⟩ := choose (no_zero_run ho.cofactor hb)
  rw [← hw'] at hn
  have pp : Nat.Prime p := by rcases hp with rfl|rfl <;> decide
  let : Fact p.Prime := ⟨pp⟩
  have hp₀ : p ∣ 10 := by rcases hp with rfl|rfl <;> decide
  have hp₁ : padicNorm p 10 < 1 := by
    simpa using (padicNorm.nat_lt_one_iff _).mpr hp₀
  rw [← mul_assoc m] at hf
  have hu := last_unit hp₀ pp hf ho.tail.tail
  simp only [pp.dvd_mul,not_or] at hu
  obtain ⟨⟨⟨hm,hr⟩,hs⟩,hq⟩ := hu
  have hsq := (List.pairwise_cons.mp ho.tail.sorted).1 q (by simp)
  have hY : 0 < Y := Nat.pos_of_ne_zero fun hz => by
    rw [hz,mul_zero] at hw
    exact (shift_pos _).ne' hw
  apply impossible hp hp₁ ((padicNorm.nat_eq_one_iff _).2 hm) _ _ _ _ _ _ _ he
  · rw [ha₁]
    exact (padicNorm.nat_eq_one_iff _).2 hr
  · rw [ha₂]
    exact (padicNorm.nat_eq_one_iff _).2 hs
  · rw [ha₃]
    exact (padicNorm.nat_eq_one_iff _).2 hq
  · simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      (padicNorm.of_nat (p := p) (a m*(10*Y)))
  · exact norm_pos (mul_ne_zero (by decide) (by exact_mod_cast (shift_pos q).ne'))
  · have hx := norm_of_dvd (p := p) (Nat.mul_dvd_mul_left 10 (width_dvd hsq.le))
    rw [hw,mul_left_comm] at hx
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hx
  · rw [padicNorm.mul,padicNorm.mul (↑(a m):ℚ)]
    exact mul_lt_mul_of_pos_right hn
      (norm_pos (mul_ne_zero (by decide) (by exact_mod_cast hY.ne')))

end DecimalFixedPoint.Cubic
