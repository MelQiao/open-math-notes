import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Positivity

/-!
# Counting possible prime divisors for one forbidden residue problem

A prime f ≤ 10^13 is assigned to p when p^e divides f-1 for some
e with e·p > 1572864. For every prime p fewer than p primes can
be assigned to p. The proof counts residues modulo 210, with no
enumeration up to the large bound.
-/

namespace DecimalFixedPoint.Span

variable {p f : ℕ} {F : Finset ℕ}

def available (p f : ℕ) : Prop :=
  f.Prime ∧ f ≤ 10^13 ∧ ∃ e : ℕ, p^e ∣ f-1 ∧ 1572864 < e*p

theorem large_p (hp : p.Prime) (h : available p f) :
    786432 < p ∧ p ∣ f-1 ∧ (p ≤ 1572864 → p^2 ∣ f-1) := by
  obtain ⟨hf,hf',e,he,hn⟩ := h
  have hpos := hf.two_le
  have hlt := Nat.le_of_dvd (by omega : 0 < f-1) he
  have hl : e < 44 := by
    by_contra! h
    have hh := (Nat.pow_le_pow_left hp.two_le 44).trans
      ((Nat.pow_le_pow_right hp.pos h).trans hlt)
    omega
  have hb : 30000 < p := by
    by_contra! h
    have := Nat.mul_le_mul (show e ≤ 43 by omega) h
    omega
  have ep : e < 3 := by
    by_contra! h
    have hh := (Nat.pow_le_pow_left hb.le 3).trans
      ((Nat.pow_le_pow_right hp.pos h).trans hlt)
    omega
  have eu := Nat.mul_le_mul_right p (show e ≤ 2 by omega)
  have eg : 0 < e := Nat.pos_of_mul_pos_right (by omega : 0 < e*p)
  have hd := (dvd_pow_self p eg.ne').trans he
  exact ⟨by omega,hd,fun h => (Nat.pow_dvd_pow p (by
    by_contra! h'
    have := Nat.mul_le_mul (show e ≤ 1 by omega) h
    omega)).trans he⟩

private theorem medium (hp : p.Prime) (ho : p ≤ 1572864)
    (h : ∀ f ∈ F, available p f) : F.card ≤ 17 := by
  by_cases hne : F.Nonempty
  · obtain ⟨f,hf⟩ := hne
    have hbig := (large_p hp (h f hf)).1
    have hsq := Nat.pow_le_pow_left hbig.le 2
    have hcard : F.card ≤ (Finset.range 17).card := by
      apply Finset.card_le_card_of_injOn (fun f => (f-1)/(p^2))
      · intro f hf
        apply Finset.mem_range.mpr
        apply (Nat.div_lt_iff_lt_mul (pow_pos hp.pos 2)).mpr
        have := (h f hf).2.1
        omega
      · intro f hf g hg he
        have hu := (large_p hp (h f hf)).2.2 ho
        have hv := (large_p hp (h g hg)).2.2 ho
        have hh := congrArg (p^2 * ·) he
        dsimp only at hh
        rw [Nat.mul_div_cancel' hu,Nat.mul_div_cancel' hv] at hh
        have := (h f hf).1.two_le
        have := (h g hg).1.two_le
        omega
    rw [Finset.card_range] at hcard
    omega
  rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
  omega

private theorem beyond (hp : p.Prime) (ho : 1572864 < p)
    (h : ∀ f ∈ F, available p f) : F.card ≤ 1488000 := by
  let wheel := (Finset.range 210).filter (Nat.Coprime 210)
  have hw : wheel.card = 48 := by decide +kernel
  have hc : F.card ≤ (Finset.range 31000 ×ˢ wheel).card := by
    apply Finset.card_le_card_of_injOn (fun f => ((f-1)/p/210,f%210))
    · intro f hf
      have hdiv := (large_p hp (h f hf)).2.1
      have hf' := (h f hf).1
      have h1 := hf'.two_le
      have h2 := (h f hf).2.1
      have hpf := Nat.le_of_dvd (by omega : 0 < f-1) hdiv
      have hu : Nat.Coprime 210 f := (hf'.coprime_iff_not_dvd.mpr
        (fun h => by have := Nat.le_of_dvd (by decide : 0 < 210) h;omega)).symm
      rw [Finset.mem_coe,Finset.mem_product]
      constructor
      · apply Finset.mem_range.mpr
        dsimp only
        rw [Nat.div_div_eq_div_mul]
        apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos hp.pos (by decide : 0 < 210))).mpr
        omega
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),
          by rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,← Nat.gcd_rec];exact hu.gcd_eq_one⟩
    · intro f hf g hg he
      obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
      have hu := (large_p hp (h f hf)).2.1
      have hv := (large_p hp (h g hg)).2.1
      have h1 := (h f hf).1.two_le
      have h2 := (h g hg).1.two_le
      have hcp : Nat.Coprime 210 p := (hp.coprime_iff_not_dvd.mpr
        (fun h => by have := Nat.le_of_dvd (by decide : 0 < 210) h;omega)).symm
      have hv' : p*((f-1)/p) ≡ p*((g-1)/p) [MOD 210] := by
        rw [Nat.mul_div_cancel' hu,Nat.mul_div_cancel' hv]
        apply Nat.ModEq.add_right_cancel' 1
        rw [Nat.sub_add_cancel (by omega : 1 ≤ f),Nat.sub_add_cancel (by omega : 1 ≤ g)]
        exact he₂
      have hy := Nat.ModEq.cancel_left_of_coprime hcp.gcd_eq_one hv'
      have hz := Nat.mod_add_div ((f-1)/p) 210
      rw [show (f-1)/p%210 = (g-1)/p%210 from hy,he₁,Nat.mod_add_div] at hz
      have hh := congrArg (p * ·) hz
      rw [Nat.mul_div_cancel' hv,Nat.mul_div_cancel' hu] at hh
      omega
  rw [Finset.card_product,Finset.card_range,hw] at hc
  omega

theorem room (hp : p.Prime) (h : ∀ f ∈ F, available p f) (hne : 786432 < p) :
    F.card + 84864 < p := by
  rcases le_or_gt p 1572864 with ho | ho
  · have := medium hp ho h
    omega
  · have := beyond hp ho h
    omega

theorem available_lt (hp : p.Prime) (h : ∀ f ∈ F, available p f) : F.card < p := by
  by_cases hne : F.Nonempty
  · obtain ⟨f,hf⟩ := hne
    have := room hp h (large_p hp (h f hf)).1
    omega
  rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.card_empty]
  exact hp.pos

end DecimalFixedPoint.Span
