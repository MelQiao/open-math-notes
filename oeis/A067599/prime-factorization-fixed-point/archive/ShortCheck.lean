import ShortRatio

/-! # Possible endings of the prime blocks with a one-digit exponent -/

namespace DecimalFixedPoint.ShortPeriod

variable {m h V w k t p e c : ℕ}

def tailOK (V e c : ℕ) : Bool :=
  [1,3,7,9].any fun u => decide (100 ∣ V*(10*u+e)+c)

def ends (V k : ℕ) : Finset ℕ :=
  (Finset.range (V+1)).filter fun c =>
    (c=k ∨ V≤10*c) ∧ tailOK V 1 c

private def good (V k : ℕ) : Bool :=
  decide ((ends V k).card≤4) && (List.range 10).all fun e =>
    decide ((0<e ∧ tailOK V e k) →
      3≤e ∧ ((ends V k).card=0 ∨ (5≤e ∧ 2*(ends V k).card<e)))

set_option maxRecDepth 4000 in
private theorem checked : rows.all (fun y => good y.1 y.2.2) := by decide +kernel

theorem last_digit (hp : p.Prime) (hl : 100≤p)
    (hd : 100 ∣ V*(10*p+e)+c) : tailOK V e c=true := by
  have h₂ : ¬2 ∣ p := fun h =>
    (by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega)
  have h₅ : ¬5 ∣ p := fun h =>
    (by have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp h; omega)
  apply List.any_eq_true.mpr
  refine ⟨p%10,by simp only [List.mem_cons,List.not_mem_nil];omega,decide_eq_true ?_⟩
  have hz : 10*(p%10) ≡ 10*p [MOD 100] := by
    unfold Nat.ModEq
    omega
  exact Nat.modEq_zero_iff_dvd.mp
    ((((hz.add_right e).mul_left V).add_right c).trans (Nat.modEq_zero_iff_dvd.mpr hd))

theorem last_cost (H : Data m h V w k t) (hp : p.Prime) (hl : 100≤p)
    (he : 0<e) (hd : shift p*shift e ∣ V*(p*shift e+e)+k) :
    3≤e ∧ ((ends V k).card=0 ∨ (5≤e ∧ 2*(ends V k).card<e)) := by
  have hc := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked _ H.row)
  have hc' : (ends V k).card≤4 := of_decide_eq_true hc.1
  by_cases hs : e<10
  · have h₁ := of_decide_eq_true (List.all_eq_true.mp hc.2 e (List.mem_range.mpr hs))
    apply h₁
    refine ⟨he,last_digit hp hl ?_⟩
    rw [shift_digit he hs,mul_comm p 10] at hd
    have hw := (Nat.lt_digits_length_iff (b:=10) (k:=1) (by decide) p).mpr
      (show 10^1≤p by omega)
    have hm : 100 ∣ shift p := pow_dvd_pow 10 (show 2 ≤ (Nat.digits 10 p).length from hw)
    exact (dvd_mul_of_dvd_left hm 10).trans hd
  omega

end DecimalFixedPoint.ShortPeriod
