import Span
import Rays

/-!
# An arithmetic progression of indices escaping short-period divisors

Suppose that f divides two terms at distance k. Then 10^(step*k) = 1
modulo b*f. For k dividing L this transports f to any index in the
same class modulo L. A single gcd computation on a small term rules
out this possibility simultaneously for all divisors of L.
-/

namespace DecimalFixedPoint.Span

open Rays

variable {s : Series} {t f i k L : ℕ}

def Clean (s : Series) (t L : ℕ) : Prop :=
  ∀ k, k ∣ L → Nat.Coprime (s.term t) (s.term (t+k))

private theorem integral (s : Series) (h₁ : s.b ∣ s.num 0)
    (h₂ : 10^s.step ≡ 1 [MOD s.b]) (i : ℕ) : s.b ∣ s.num i := by
  rw [Series.num,mul_zero,add_zero] at h₁
  have ht := (((h₂.pow i).mul_left (10^s.d)).mul_left s.c).add_right 1
  rw [← pow_mul,← pow_add,one_pow,mul_one] at ht
  exact (ht.dvd_iff (dvd_refl s.b)).mpr h₁

theorem extract (h₁ : s.b*f ∣ s.num t) (h₂ : s.b*f ∣ s.num (t+k)) :
    10^(s.step*k) ≡ 1 [MOD s.b*f] := by
  have hh := (Nat.modEq_zero_iff_dvd.mpr h₁).mul_right (10^(s.step*k))
  rw [Series.num,add_mul,one_mul,zero_mul,mul_assoc,← pow_add] at hh
  rw [Series.num,mul_add,← add_assoc] at h₂
  exact Nat.ModEq.add_left_cancel' _ (hh.trans (Nat.modEq_zero_iff_dvd.mpr h₂).symm)

theorem escape (hint : ∀ i, s.b ∣ s.num i) (hs : safe (s.term t) s.step L)
    (i : ℕ) : Clean s (t+L*i) L := by
  intro k hk
  let f := Nat.gcd (s.term (t+L*i)) (s.term (t+L*i+k))
  have h₁ : s.b*f ∣ s.num (t+L*i) :=
    (Nat.dvd_div_iff_mul_dvd (hint _)).mp (Nat.gcd_dvd_left _ _)
  have h₂ : s.b*f ∣ s.num (t+L*i+k) :=
    (Nat.dvd_div_iff_mul_dvd (hint _)).mp (Nat.gcd_dvd_right _ _)
  have hL : 10^(s.step*L) ≡ 1 [MOD s.b*f] := by
    obtain ⟨r,hr⟩ := hk
    have h := (extract h₁ h₂).pow r
    rw [one_pow,← pow_mul,mul_assoc,← hr] at h
    exact h
  have hmul := (((hL.pow i).mul_left (10^(s.d+s.step*t))).mul_left s.c).add_right 1
  rw [one_pow,mul_one,← pow_mul,mul_assoc s.step,← pow_add,add_assoc s.d,← mul_add] at hmul
  have hf : f ∣ s.term t :=
    (Nat.dvd_div_iff_mul_dvd (hint _)).mpr ((hmul.dvd_iff (dvd_refl _)).mp h₁)
  exact Nat.coprime_iff_gcd_eq_one.mpr (hs f hf (hL.of_dvd (dvd_mul_left _ _)))

private theorem repeat_of_eq {a b : ℕ} (hint : ∀ i, s.b ∣ s.num i) (hd : 0 < s.d)
    (hf : f ∣ s.term t) (h : a < b)
    (he : s.term (t+a) ≡ s.term (t+b) [MOD f]) : f ∣ s.term (t+(b-a)) := by
  have h₀ := (Nat.dvd_div_iff_mul_dvd (hint t)).mp hf
  have hc : Nat.Coprime 10 (s.b*f) := by
    apply Nat.Coprime.coprime_dvd_right h₀
    have hpos : 0 < s.d+s.step*t := by omega
    rw [Series.num,← Nat.sub_add_cancel hpos,pow_succ,← mul_assoc,add_comm]
    exact (Nat.coprime_add_mul_right_right _ _ _).mpr (Nat.coprime_one_right _)
  have hv := he.mul_left' s.b
  rw [Series.term,Series.term,Nat.mul_div_cancel' (hint _),Nat.mul_div_cancel' (hint _)] at hv
  have expand (x : ℕ) : s.num (x+a) =
      10^(s.step*a)*(s.c*10^(s.d+s.step*x))+1 := by
    rw [Series.num,mul_add,← add_assoc,pow_add,← mul_assoc,mul_comm _ (10^(s.step*a))]
  rw [show t+b = t+(b-a)+a by omega,expand,expand] at hv
  have hu := Nat.ModEq.cancel_left_of_coprime (hc.pow_left (s.step*a)).symm
    (Nat.ModEq.add_right_cancel' _ hv)
  exact (Nat.dvd_div_iff_mul_dvd (hint _)).mpr
    (((hu.add_right 1).dvd_iff (dvd_refl _)).mp h₀)

theorem repeat_le (hint : ∀ i, s.b ∣ s.num i) (hd : 0 < s.d) (hf : f ∣ s.term t)
    (hpos : 0 < f) : ∃ k, 1 ≤ k ∧ k ≤ f ∧ f ∣ s.term (t+k) := by
  let bin (i : Fin (f+1)) : Fin f := ⟨s.term (t+i.val) % f,Nat.mod_lt _ hpos⟩
  obtain ⟨a,b,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt bin (by simp)
  have heq : s.term (t+a.val) ≡ s.term (t+b.val) [MOD f] := congrArg Fin.val he
  rcases lt_or_gt_of_ne (show a.val ≠ b.val from fun h => hne (Fin.ext h)) with hl | hl
  · exact ⟨_,by omega,by omega,repeat_of_eq hint hd hf hl heq⟩
  · exact ⟨_,by omega,by omega,repeat_of_eq hint hd hf hl heq.symm⟩

theorem large_factor {j : ℕ} (hint : ∀ i, s.b ∣ s.num i) (hd : 0 < s.d)
    (hc : Clean s t (common j 0)) (hf : f ∣ s.term t) (hpos : 1 < f) : 2^j < f := by
  by_contra! h
  obtain ⟨k,hl,hh,ht⟩ := repeat_le hint hd hf (by omega)
  have hk : k ∣ common j 0 := divides hl (by omega)
  have hv := Nat.dvd_gcd hf ht
  rw [Nat.coprime_iff_gcd_eq_one.mp (hc k hk),Nat.dvd_one] at hv
  omega

theorem first_integral : ∀ i, first.b ∣ first.num i :=
  integral first (by decide +kernel) (by decide +kernel)

theorem second_integral : ∀ i, second.b ∣ second.num i :=
  integral second (by decide +kernel) (by decide +kernel)

/-- Arbitrarily late indices evade every divisor recurring within the next 2^j steps. -/
theorem arbitrarily_late {j : ℕ} (hint : ∀ i, s.b ∣ s.num i) (hd : 0 < s.d)
    (hs : safe (s.term t) s.step (common j 0)) (N : ℕ) :
    ∃ u, N ≤ u ∧ (∀ k, 1 ≤ k → k ≤ 2^j → Nat.Coprime (s.term u) (s.term (u+k))) ∧
      ∀ f, f ∣ s.term u → 1 < f → 2^j < f := by
  have hc := escape hint hs N
  have ht := Nat.le_mul_of_pos_left N (pos j 0)
  exact ⟨t+common j 0*N,by omega,fun k hl hh => hc k (divides hl (by omega)),
    fun _ hf => large_factor hint hd hc hf⟩

end DecimalFixedPoint.Span
