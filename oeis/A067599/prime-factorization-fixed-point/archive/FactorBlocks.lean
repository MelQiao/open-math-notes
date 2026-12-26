import RayLift
import Mathlib.FieldTheory.Finite.Basic

/-! # Arbitrarily many large prime divisors on blocks in any arithmetic progression -/

namespace DecimalFixedPoint.Rays

variable {s : Series} {r : ℕ}

/-- A later term can be made a multiple of the current one with coprime quotient.
The whole subprogression preserves divisibility by the current term. -/
private theorem extend (h : IntegralRay s) (hc : 0 < s.c) (hd : 0 < s.d)
    (t : ℕ) (hr : 0 < r) :
    ∃ w, 0 < w ∧ ∀ j, ∃ z, s.term (t+r*(w*j)) = s.term t * (1+s.term t*z) ∧
      (0 < j → 1 < 1+s.term t*z) := by
  let x := s.term t
  have he : s.b*x = s.num t := Nat.mul_div_cancel' (h.dvd _)
  have hn : 0 < s.num t := Nat.succ_pos _
  have hx : 0 < x := Nat.pos_of_dvd_of_pos (he ▸ dvd_mul_left _ _) hn
  have ht : Nat.Coprime 10 (s.b*x) := by
    have hpos : 0 < s.d+s.step*t := by omega
    rw [he,Series.num,← Nat.sub_add_cancel hpos,pow_succ,← mul_assoc,add_comm]
    exact (Nat.coprime_add_mul_right_right _ _ _).mpr (Nat.coprime_one_right _)
  let m := s.b*x*x
  have hm : Nat.Coprime 10 m := ht.mul_right
    (Nat.Coprime.coprime_dvd_right (dvd_mul_left x s.b) ht)
  have hw : 0 < m.totient := Nat.totient_pos.mpr (Nat.mul_pos (Nat.mul_pos h.den hx) hx)
  refine ⟨m.totient, hw, ?_⟩
  intro j
  let u := t+r*(m.totient*j)
  have hl : s.num t ≤ s.num u := by
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _))) _
  have ha : s.num u ≡ s.num t [MOD m] := by
    have hpow := (Nat.ModEq.pow_totient hm).pow (s.step*r*j)
    rw [← pow_mul,one_pow,
      show m.totient*(s.step*r*j) = s.step*(r*(m.totient*j)) by ring] at hpow
    have eq := ((hpow.mul_left (10^(s.d+s.step*t))).mul_left s.c).add_right 1
    rw [mul_one,← pow_add,add_assoc,← mul_add] at eq
    exact eq
  obtain ⟨z,hz⟩ := (Nat.modEq_iff_dvd' hl).mp ha.symm
  have heq : s.num u = s.b * (x*(1+x*z)) := by
    calc
      _ = s.num t + m*z := by omega
      _ = _ := by rw [← he]; unfold m; ring
  refine ⟨z, Nat.mul_left_cancel h.den ((Nat.mul_div_cancel' (h.dvd u)).trans heq), ?_⟩
  intro hj
  have hu : t < u := Nat.lt_add_of_pos_right (Nat.mul_pos hr (Nat.mul_pos hw hj))
  have hh : s.num t < s.num u := by
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide)
      (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hu h.growth) _)) hc) _
  rw [heq,← he,← mul_assoc] at hh
  exact Nat.lt_of_mul_lt_mul_left (by rw [mul_one]; exact hh : s.b*x*1 < s.b*x*(1+x*z))

private theorem accumulate (h : IntegralRay s) (hc : 0 < s.c) (hd : 0 < s.d)
    (t : ℕ) (hr : 0 < r) (n : ℕ) :
    ∃ (i : ℕ) (S : Finset ℕ), n ≤ S.card ∧ ∀ p ∈ S, p.Prime ∧ p ∣ s.term (t+r*i) := by
  induction n with
  | zero => exact ⟨0, ∅, by simp⟩
  | succ n ih =>
    obtain ⟨i,S,hS,hs⟩ := ih
    obtain ⟨w,_,hw⟩ := extend h hc hd (t+r*i) hr
    obtain ⟨z,he,hz⟩ := hw 1
    rw [mul_one,add_assoc,← mul_add] at he
    obtain ⟨p,hp,hf⟩ := Nat.exists_prime_and_dvd (hz one_pos).ne'
    have hnot : p ∉ S := by
      intro he'
      exact hp.not_dvd_one ((Nat.dvd_add_iff_left
        (dvd_mul_of_dvd_left (hs p he').2 z)).mpr hf)
    refine ⟨i+w,insert p S,by rw [Finset.card_insert_of_notMem hnot]; omega,?_⟩
    intro q hq
    rw [he]
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact ⟨hp,dvd_mul_of_dvd_right hf _⟩
    · exact ⟨(hs q hq).1,dvd_mul_of_dvd_left (hs q hq).2 _⟩

/-- On a whole subprogression, k fixed distinct primes greater than N divide every term. -/
theorem many_prime_divisors (h : IntegralRay s) (hc : 0 < s.c) (hd : 0 < s.d)
    (t : ℕ) (hr : 0 < r) (k N : ℕ) :
    ∃ (i w : ℕ) (S : Finset ℕ), 0 < w ∧ k ≤ S.card ∧
      ∀ p ∈ S, p.Prime ∧ N < p ∧ ∀ j, p ∣ s.term (t+r*(i+w*j)) := by
  obtain ⟨i,S,hS,hs⟩ := accumulate h hc hd t hr (k+(N+1))
  obtain ⟨w,hw,hu⟩ := extend h hc hd (t+r*i) hr
  refine ⟨i,w,S \ Finset.range (N+1),hw,?_,?_⟩
  · have hh := Finset.le_card_sdiff (Finset.range (N+1)) S
    rw [Finset.card_range] at hh
    omega
  intro p hp
  obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hp
  rw [Finset.mem_range] at hn
  refine ⟨(hs p hm).1,by omega,?_⟩
  intro j
  obtain ⟨z,he,_⟩ := hu j
  rw [mul_add,← add_assoc,he]
  exact dvd_mul_of_dvd_left (hs p hm).2 _

/-- Every progression has a subprogression of starting points of length-L blocks.
At each offset in the block, k fixed primes above N work for all repetitions. -/
theorem prime_blocks (h : IntegralRay s) (hc : 0 < s.c) (hd : 0 < s.d)
    (t : ℕ) (hr : 0 < r) (k N L : ℕ) :
    ∃ i w, 0 < w ∧ ∀ a < L, ∃ S : Finset ℕ, k ≤ S.card ∧
      ∀ p ∈ S, p.Prime ∧ N < p ∧ ∀ j, p ∣ s.term (t+r*(i+w*j)+a) := by
  induction L with
  | zero => exact ⟨0,1,one_pos,fun _ hh => (Nat.not_lt_zero _ hh).elim⟩
  | succ L ih =>
    obtain ⟨i,w,hw,hh⟩ := ih
    obtain ⟨u,v,S,hv,hs,hs'⟩ := many_prime_divisors h hc hd (t+r*i+L)
      (Nat.mul_pos hr hw) k N
    refine ⟨i+w*u,w*v,Nat.mul_pos hw hv,?_⟩
    intro a ha
    rcases (Nat.le_of_lt_succ ha).eq_or_lt with rfl | ha
    · refine ⟨S,hs,?_⟩
      intro p hp
      obtain ⟨hp',hn,hq⟩ := hs' p hp
      refine ⟨hp',hn,?_⟩
      intro j
      convert hq (j) using 2
      ring
    · obtain ⟨T,ht,ht'⟩ := hh a ha
      refine ⟨T,ht,?_⟩
      intro p hp
      obtain ⟨hp',hn,hq⟩ := ht' p hp
      refine ⟨hp',hn,?_⟩
      intro j
      rw [add_assoc i,mul_assoc w,← mul_add]
      exact hq _

end DecimalFixedPoint.Rays
