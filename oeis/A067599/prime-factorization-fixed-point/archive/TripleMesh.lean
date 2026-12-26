import TripleLabels

/-! # A common multiple for all divisors shared by three coefficients -/

namespace DecimalFixedPoint.Triple

open Finset

variable {A B C D E F f s i j k l : ℕ}

private theorem plus_one {u : ℕ} (h : f ∣ u+1) (n : ℕ) :
    (u^n)^2 ≡ 1 [MOD f] := by
  have he := Nat.modEq_zero_iff_dvd.mpr h
  have hu := he.mul_left u
  rw [mul_add,mul_one,mul_zero,← pow_two] at hu
  have h2 : u^2 ≡ 1 [MOD f] := Nat.ModEq.add_right_cancel' u
    (hu.trans (by rw [add_comm]; exact he.symm))
  simpa only [← pow_mul,one_pow,Nat.mul_comm n] using h2.pow n

private theorem insert (ha : f ∣ A*10^D+1) (hb : f ∣ B*10^E+1) (hc : f ∣ C*10^F+1)
    (w j k l : ℕ) :
    (w*(A*10^D)^j*(B*10^E)^k*(C*10^F)^l)^2 ≡ w^2 [MOD f] := by
  simpa only [mul_pow,mul_one] using
    ((((Nat.ModEq.refl (n := f) (w^2)).mul (plus_one ha j)).mul
      (plus_one hb k)).mul (plus_one hc l))

private theorem same (ha : f ∣ A*10^D+1) (hb : f ∣ B*10^E+1) (hc : f ∣ C*10^F+1)
    (h : i+D*s+E*s+F*s = s+D*j+E*k+F*l) :
    (word A B C i j k l)^2 ≡ (word A B C s s s s)^2 [MOD f] := by
  have he : word A B C i j k l*(A*10^D)^s*(B*10^E)^s*(C*10^F)^s =
      word A B C s s s s*(A*10^D)^j*(B*10^E)^k*(C*10^F)^l := by
    have h' := congrArg (fun x : ℕ => 10^x) h
    simp only [pow_add,pow_mul] at h'
    unfold word
    simp only [mul_pow]
    convert congrArg (fun x : ℕ => x*A^j*B^k*C^l*A^s*B^s*C^s) h' using 1 <;> ring
  exact (insert ha hb hc _ s s s).symm.trans (by rw [he]; exact insert ha hb hc _ j k l)

private def diff (a b : ℕ) := if a = b then 1 else (a-b)+(b-a)

private theorem diff_dvd {a b : ℕ} (h : a ≡ b [MOD f]) (hne : a ≠ b) : f ∣ diff a b := by
  rw [diff,if_neg hne]
  rcases le_total a b with hi|hi
  · rw [Nat.sub_eq_zero_of_le hi,zero_add]
    exact (Nat.modEq_iff_dvd' hi).mp h
  rw [Nat.sub_eq_zero_of_le hi,add_zero]
  exact (Nat.modEq_iff_dvd' hi).mp h.symm

def mesh (A B C s : ℕ) :=
  ∏ i ∈ range (2*s), ∏ j ∈ range (2*s), ∏ k ∈ range (2*s), ∏ l ∈ range (2*s),
    diff ((word A B C i j k l)^2) ((word A B C s s s s)^2)

theorem mesh_pos (A B C s : ℕ) : 0 < mesh A B C s := by
  apply prod_pos
  intro i _
  apply prod_pos
  intro j _
  apply prod_pos
  intro k _
  apply prod_pos
  intro l _
  unfold diff
  split <;> omega

theorem mesh_dvd (ha : Marked A) (hb : Marked B) (hc : Marked C)
    (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C)
    (hA : f ∣ A*10^D+1) (hB : f ∣ B*10^E+1) (hC : f ∣ C*10^F+1)
    (hs : 1+D+E+F < s^3) : f ∣ mesh A B C s := by
  obtain ⟨i,hi,j,hj,k,hk,l,hl,hne,he⟩ := labels hs
  unfold mesh
  refine dvd_trans ?_ (dvd_prod_of_mem _ (mem_range.mpr hi))
  refine dvd_trans ?_ (dvd_prod_of_mem _ (mem_range.mpr hj))
  refine dvd_trans ?_ (dvd_prod_of_mem _ (mem_range.mpr hk))
  refine dvd_trans ?_ (dvd_prod_of_mem _ (mem_range.mpr hl))
  apply diff_dvd (same hA hB hC he)
  exact fun h => hne (independent ha hb hc hab hac hbc
    ((Nat.pow_left_inj (by decide : 2 ≠ 0)).mp h))

private theorem word_le (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (hi : i ≤ 2*s) (hj : j ≤ 2*s) (hk : k ≤ 2*s) (hl : l ≤ 2*s) :
    (word A B C i j k l)^2 ≤ (10*A*B*C)^(4*s) := by
  rw [show 4*s = (2*s)*2 by omega,pow_mul]
  apply Nat.pow_le_pow_left
  simp only [word,mul_pow]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) hi) (Nat.pow_le_pow_right ha hj))
    (Nat.pow_le_pow_right hb hk)) (Nat.pow_le_pow_right hc hl)

theorem mesh_le (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (s : ℕ) :
    mesh A B C s ≤ (10*A*B*C)^(64*s^5) := by
  calc
    _ ≤ ∏ _i ∈ range (2*s), ∏ _j ∈ range (2*s), ∏ _k ∈ range (2*s),
        ∏ _l ∈ range (2*s), (10*A*B*C)^(4*s) := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro i hi
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro j hj
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro k hk
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro l hl
      have h1 := word_le ha hb hc (mem_range.mp hi).le (mem_range.mp hj).le
        (mem_range.mp hk).le (mem_range.mp hl).le
      have h : s ≤ 2*s := by omega
      have h2 := word_le ha hb hc h h h h
      have hp : 0 < (10*A*B*C)^(4*s) := by positivity
      unfold diff
      split <;> omega
    _ = _ := by
      simp only [prod_const,card_range,← pow_mul]
      ring

end DecimalFixedPoint.Triple
