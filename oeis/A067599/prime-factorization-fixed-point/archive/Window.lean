import PeriodLift

/-!
# Equality of decimal substrings of a candidate final prime

Offsets start at zero on the right. The window is padded to width w.
The carry into position i is represented by its value plus one.
-/

namespace DecimalFixedPoint.Progression

variable {m q B i j w d : ℕ}

def window (q w i : ℕ) := q / 10^i % 10^w

private theorem carry (he : B*q ≡ 1 [MOD 10^d]) (hi : i+w ≤ d) :
    ∃ c, c ≤ B ∧ (c = 0 ↔ i = 0) ∧ 10^i*c+1 ≡ 10^i [MOD B] ∧
      B*(q/10^i)+c ≡ 1 [MOD 10^w] := by
  have hx := Nat.one_le_pow i 10 (by decide)
  have he' := he.of_dvd (pow_dvd_pow 10 hi)
  rw [pow_add] at he'
  have hco : B*(q%10^i)+(10^i-1) ≡ 0 [MOD 10^i] := by
    have ht := ((Nat.mod_modEq q (10^i)).mul_left B).trans
      (he'.of_dvd (dvd_mul_right _ _))
    have ht' := ht.add_right (10^i-1)
    rw [Nat.add_sub_of_le hx] at ht'
    exact ht'.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  obtain ⟨c,hc⟩ := Nat.modEq_zero_iff_dvd.mp hco
  have hc' : 10^i*c+1=B*(q%10^i)+10^i := by omega
  refine ⟨c,?_,?_,?_,?_⟩
  · have hr := Nat.mod_lt q (show 0 < 10^i by omega)
    by_contra! hh
    have ht := Nat.mul_le_mul_left (10^i) hh
    have hs := Nat.mul_le_mul_left B hr
    linarith only [hc',ht,hs]
  · constructor
    · rintro rfl
      rw [mul_zero] at hc
      by_contra! h
      have hv := Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ i by omega)
      omega
    rintro rfl
    simpa [Nat.mod_one] using hc.symm
  · rw [hc']
    exact Nat.ModEq.modulus_mul_add
  apply Nat.ModEq.mul_left_cancel' (by positivity : 10^i ≠ 0)
  have ht : 10^i*(B*(q/10^i)+c) = B*q + (10^i-1) := by
    rw [mul_add,← hc,← add_assoc,mul_left_comm,← mul_add,add_comm (10^i * _),
      Nat.mod_add_div]
  rw [ht,mul_one]
  simpa only [Nat.add_sub_of_le hx] using he'.add_right (10^i-1)

private theorem same {G : ℕ} (he : B*q ≡ 1 [MOD 10^d]) (hc : Nat.Coprime 10 B)
    (hg : G ∣ B) (hu : 1 ≡ 10^(j-i) [MOD G]) (hb : B < 10^w*G) (hij : i < j) (hj : j+w ≤ d) :
    window q w i = window q w j ↔ 0 < i ∧ 1 ≡ 10^(j-i) [MOD B] := by
  obtain ⟨x,hx,hx0,hi,hi'⟩ := carry (i:=i) (w:=w) he (by omega)
  obtain ⟨y,hy,hy0,hj,hj'⟩ := carry he hj
  have ht := hi.mul_left (10^(j-i))
  rw [mul_add,← mul_assoc,← pow_add,Nat.sub_add_cancel hij.le,mul_one] at ht
  have hkg := Nat.Coprime.coprime_dvd_right hg hc
  have heq : window q w i = window q w j ↔ x=y := by
    change q/10^i ≡ q/10^j [MOD 10^w] ↔ x=y
    have ht'' := hi'.trans hj'.symm
    constructor
    · intro ht'
      have hx' := Nat.ModEq.add_left_cancel (ht'.mul_left B) ht''
      have h₁ := Nat.ModEq.add_right_cancel hu.symm ((ht.trans hj.symm).of_dvd hg)
      have h₂ := Nat.ModEq.cancel_left_of_coprime (hkg.pow_left j).symm h₁
      have h₃ := Nat.mod_lcm hx' h₂
      rw [(hkg.pow_left w).lcm_eq_mul] at h₃
      exact h₃.eq_of_lt_of_lt (hx.trans_lt hb) (hy.trans_lt hb)
    rintro rfl
    exact Nat.ModEq.cancel_left_of_coprime (hc.pow_left w)
      (Nat.ModEq.add_right_cancel' _ ht'')
  rw [heq]
  constructor
  · rintro rfl
    exact ⟨by omega,Nat.ModEq.add_left_cancel' _ (hj.trans ht.symm)⟩
  rintro ⟨h,h'⟩
  have hv := Nat.ModEq.add_right_cancel h'.symm (ht.trans hj.symm)
  have hu := Nat.ModEq.cancel_left_of_coprime (hc.pow_left j).symm hv
  exact le_antisymm (hu.le_of_lt_add (by omega)) (hu.symm.le_of_lt_add (by omega))

theorem window_iff (he : (m-10)*q ≡ 1 [MOD 10^d]) (hc : Nat.Coprime 10 (m-10))
    (hb : m-10 < 10^w*Nat.gcd (m-10) 9) (hij : i < j) (hj : j+w ≤ d) :
    window q w i = window q w j ↔ 0 < i ∧ period m ∣ j-i := by
  have h₁ : 1 ≡ 10 [MOD Nat.gcd (m-10) 9] :=
    (Nat.modEq_iff_dvd' (by decide)).mpr (Nat.gcd_dvd_right _ _)
  have h := h₁.pow (j-i)
  rw [one_pow] at h
  rw [same he hc (Nat.gcd_dvd_left _ _) h hb hij hj,order_iff,Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))]


/-- The terminal window occurs once. The others recur with exact step period m. -/
theorem window_card (he : (m-10)*q ≡ 1 [MOD 10^d]) (hc : Nat.Coprime 10 (m-10))
    (hb : m-10 < 10^w*Nat.gcd (m-10) 9) (hh : 0 < period m) :
    ((Finset.range (d-w+1)).image (window q w)).card = min (d-w) (period m)+1 := by
  let s := Finset.range (min (d-w) (period m)+1)
  have hu (i : ℕ) (hi : i ∈ s) : i ≤ d-w ∧ i ≤ period m := by
    simpa only [s,Finset.mem_range,Nat.lt_succ_iff,le_min_iff] using hi
  have neq (i j : ℕ) (_hi : i ∈ s) (hj : j ∈ s) (hij : i < j) :
      window q w i ≠ window q w j := by
    obtain ⟨hj₁,hj₂⟩ := hu j hj
    intro h
    obtain ⟨h₀,h₁⟩ := (window_iff he hc hb hij (by omega)).mp h
    have h₂ := Nat.le_of_dvd (by omega) h₁
    omega
  have hsmall : Set.InjOn (window q w) ↑s := by
    intro i hi j hj hij
    rcases lt_trichotomy i j with h|h|h
    · exact (neq i j hi hj h hij).elim
    · exact h
    · exact (neq j i hj hi h hij.symm).elim
  have hs : (Finset.range (d-w+1)).image (window q w) = s.image (window q w) := by
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_range] at hj
      by_cases hj' : j ≤ period m
      · exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩
      let i := (j-1)%period m+1
      have hi : i ≤ period m := Nat.mod_lt _ hh
      have hi' : 0 < i := Nat.succ_pos _
      have ht := Nat.mod_add_div (j-1) (period m)
      have hd : period m ∣ j-i := ⟨(j-1)/period m,by dsimp [i]; omega⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),
        (window_iff he hc hb (by omega) (by omega)).mpr ⟨hi',hd⟩⟩
    · apply Finset.image_subset_image
      intro i hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hu i hi).1)
  rw [hs,Finset.card_image_of_injOn hsmall,Finset.card_range]


/-- Count distinct substrings in q, with leading zeros in a substring allowed.
Use only with w ≤ the number of digits of q. -/
def diversity (q w : ℕ) := ((Finset.range ((Nat.digits 10 q).length-w+1)).image
  (window q w)).card

theorem window_fixed (hm : 2 ≤ m) (hq : q.Prime) (hmax : ∀ p ∈ m.primeFactors, p < q)
    (he : OeisA67599.a (m*q) = m*q) (hb : m-10 < 10^w*Nat.gcd (m-10) 9) :
    diversity q w = min ((Nat.digits 10 q).length-w) (period m)+1 := by
  have ht := (last_prime_iff hm hq hmax).mp he
  have hd : fits m (Nat.digits 10 q).length := ⟨q,ht.symm⟩
  apply window_card _ (coprime hd) hb (period_bounds hd).1
  rw [ht,shift,mul_comm _ (10^_)]
  exact Nat.ModEq.modulus_mul_add

end DecimalFixedPoint.Progression
