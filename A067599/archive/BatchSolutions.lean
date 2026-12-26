import BatchWords

/-! # Applying both tuple bounds to the original decimal encoding -/

namespace DecimalFixedPoint.Batch

open OeisA67599 PolyTail DecimalFixedPoint.Odd

variable {h P T R I b J B E : ℕ} {x : Rows h}

/-- The hypotheses for a tuple with a common final factorization. -/
structure Right (P T b : ℕ) (x : Rows h) : Prop where
  indices : Function.Injective x.idx
  large : ∀ j, b ≤ x.prime j
  small : ∀ j, x.idx j < P*b
  units : P.Coprime x.shared
  cop : ∀ j, (x.prime j).Coprime (10*T) ∧ P.Coprime (x.prime j)
  digits : ∃ l, T = sw l ∧ x.shared = l.prod ∧
    ∀ j, ∃ m, Ordered m (x.prime j::l) ∧ shift (x.prime j) = P ∧
      x.value (d := 10*T) j = m*x.prime j ∧
      a (m*x.prime j*l.prod) = m*x.prime j*l.prod

private theorem right_data (hs : Right P T b x) :
    (∀ j, (x.prime j).Prime) ∧ (∀ j, x.prime j ∣ x.value (d := 10*T) j) ∧
    Suffix (10*T) P x ∧
    ∃ c, ∀ j, x.value (d := 10*T) j*x.shared =
      T*a (x.value (d := 10*T) j)+c := by
  obtain ⟨l,ht,hu,hl⟩ := hs.digits
  refine ⟨?_,?_,?_,word l,?_⟩
  · intro j
    obtain ⟨_,ho,_⟩ := hl j
    exact ho.primes _ List.mem_cons_self
  · intro j
    obtain ⟨_,_,_,he,_⟩ := hl j
    rw [he]
    exact dvd_mul_left _ _
  · intro j
    obtain ⟨m,ho,hp,he,hf⟩ := hl j
    have hd := split ho hf
    refine ⟨a m,sw l+word l,ht.symm ▸ hd.1,hp ▸ lt_shift _,?_⟩
    rw [he,hu,ht,← hp]
    exact hd.2.1
  · intro j
    obtain ⟨_,ho,_,he,hf⟩ := hl j
    rw [he,hu,ht]
    exact (split ho hf).2.2.1

theorem right_fits (ht : 0 < T) (hs : Right P T b x) :
    Fits a (10*T) T b x ∧ Suffix (10*T) P x := by
  obtain ⟨hp,hd,he,hc⟩ := right_data hs
  refine ⟨⟨hs.indices,?_,hp,hs.large,hd,hc⟩,he⟩
  have hv (j) : x.prime j = ((x.start*x.shared/(10*T))%P+
      (x.shared%P)*x.idx j)%P := by
    obtain ⟨_,_,hw,hq,hy⟩ := he j
    exact read_suffix (Nat.mul_pos (by decide) ht) hw hq hy
  intro i j hij
  have eq : x.idx i ≡ x.idx j [MOD P] := by
    have hl : (x.shared%P)*x.idx i ≡ (x.shared%P)*x.idx j [MOD P] :=
      Nat.ModEq.add_left_cancel (Nat.ModEq.refl ((x.start*x.shared/(10*T))%P))
        (show _ ≡ _ [MOD P] from (hv i).symm.trans (hij.trans (hv j)))
    have hu : P.Coprime (x.shared%P) := by
      unfold Nat.Coprime
      rw [Nat.gcd_comm, ← Nat.gcd_rec]
      exact hs.units
    exact Nat.ModEq.cancel_left_of_coprime hu hl
  have ep : x.idx i ≡ x.idx j [MOD x.prime i] := by
    have hd₁ := Nat.modEq_zero_iff_dvd.mpr (hd i)
    have hd₂ := Nat.modEq_zero_iff_dvd.mpr (hd j)
    rw [← hij] at hd₂
    exact Nat.ModEq.cancel_left_of_coprime (hs.cop i).1
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl x.start) (hd₁.trans hd₂.symm))
  have e := (Nat.modEq_and_modEq_iff_modEq_mul (hs.cop i).2).mp ⟨eq,ep⟩
  have hv' := Nat.mul_le_mul_left P (hs.large i)
  exact hs.indices (e.eq_of_lt_of_lt ((hs.small i).trans_le hv') ((hs.small j).trans_le hv'))

/-- The hypotheses for a tuple with a common initial factorization. -/
structure Left (P T b : ℕ) (x : Rows h) : Prop where
  indices : Function.Injective x.idx
  large : ∀ j, b ≤ x.prime j
  wide : 10*T ≤ x.shared*b
  start : x.start = a x.shared*P*(10*T)/x.shared
  digits : ∀ j, ∃ l, T = sw l ∧ Ordered x.shared (x.prime j::l) ∧
    shift (x.prime j) = P ∧ x.value (d := 1) j = x.prime j*l.prod ∧
    a (x.shared*x.prime j*l.prod) = x.shared*x.prime j*l.prod

private theorem left_data (hs : Left P T b x) :
    (∀ j, (x.prime j).Prime) ∧ (∀ j, x.prime j ∣ x.value (d := 1) j) ∧
    Prefix a (10*T) P x ∧
    ∃ c, ∀ j, x.value (d := 1) j*x.shared =
      1*a (x.value (d := 1) j)+c := by
  refine ⟨?_,?_,⟨hs.start,?_⟩,a x.shared*P*(10*T),?_⟩
  · intro j
    obtain ⟨_,_,ho,_⟩ := hs.digits j
    exact ho.primes _ List.mem_cons_self
  · intro j
    obtain ⟨_,_,_,_,he,_⟩ := hs.digits j
    rw [he]
    exact dvd_mul_right _ _
  · intro j
    obtain ⟨l,ht,ho,hp,he,hf⟩ := hs.digits j
    have hd := split ho hf
    refine ⟨sw l+word l,ht.symm ▸ hd.1,?_⟩
    rw [he,ht,← hp]
    exact hd.2.2.2.2
  · intro j
    obtain ⟨_,ht,ho,hp,he,hf⟩ := hs.digits j
    rw [he,ht,← hp,one_mul,add_comm]
    exact (split ho hf).2.2.2.1


theorem left_fits (hs : Left P T b x) :
    Fits a 1 1 b x ∧ Prefix a (10*T) P x := by
  obtain ⟨hp,hd,he,hc⟩ := left_data hs
  refine ⟨⟨hs.indices,?_,hp,hs.large,hd,hc⟩,he⟩
  intro i j hij
  let K := x.shared*x.prime i
  have hw : 10*T ≤ K := hs.wide.trans (Nat.mul_le_mul_left _ (hs.large i))
  obtain ⟨c,hi,ei⟩ := he.2 i
  obtain ⟨e,hj,ej⟩ := he.2 j
  have h₁ : x.value (d := 1) i*x.shared ≡ 0 [MOD K] := by
    exact Nat.modEq_zero_iff_dvd.mpr (by
      rw [mul_comm]
      exact Nat.mul_dvd_mul_left x.shared (hd i))
  have h₂ : x.value (d := 1) j*x.shared ≡ 0 [MOD K] := by
    exact Nat.modEq_zero_iff_dvd.mpr (by
      rw [mul_comm]
      exact Nat.mul_dvd_mul_left x.shared (hij.symm ▸ hd j))
  rw [ei] at h₁
  rw [ej,← hij] at h₂
  have hm := Nat.ModEq.add_left_cancel (Nat.ModEq.refl
    (a x.shared*P*(10*T)+10*T*x.prime i)) (h₁.trans h₂.symm)
  have heq := hm.eq_of_lt_of_lt (hi.trans_le hw) (hj.trans_le hw)
  have hpos := ((hs.digits i).choose_spec.2.1).cofactor
  rw [← hij,← heq,← ei] at ej
  have h := Nat.mul_right_cancel (show 0 < x.shared by omega) ej
  simp only [Rows.value,one_mul] at h
  exact hs.indices (Nat.add_left_cancel h.symm)

theorem four_solutions (s : Finset (Rows 4))
    (ht : 0 < T) (hp : 0 < P) (hb : 0 < b)
    (hs : ∀ x ∈ s, Right P T b x)
    (hi : ∀ x ∈ s, ∀ j, x.idx j < I)
    (hl : ∀ x ∈ s, x.start < B*b^4) :
    s.card ≤ P^2*(I^4*B) :=
  four_rows s (Nat.mul_pos (by decide) ht) hp hb
    (fun x hx => (right_fits ht (hs x hx)).1) hi hl
    (fun x hx => (right_fits ht (hs x hx)).2)

theorem five_solutions (s : Finset (Rows 5))
    (ht : 0 < T) (hb : 0 < b)
    (hs : ∀ x ∈ s, Left P T b x)
    (hi : ∀ x ∈ s, ∀ j, x.idx j < I)
    (hl : ∀ x ∈ s, x.start < B*b^5)
    (h₁ : ∀ x ∈ s, I*x.shared < J*(10*T))
    (h₂ : ∀ x ∈ s, x.shared ≤ E*(10*T)) :
    s.card ≤ (J*(E*3^5))*(I^5*B) := by
  refine five_rows s (Nat.mul_pos (by decide) ht) hb
    (fun x hx => (left_fits (hs x hx)).1) hi hl
    (fun x hx => (left_fits (hs x hx)).2) h₁ h₂ ?_
  intro x hx
  obtain ⟨_,_,ho,_⟩ := (hs x hx).digits 0
  exact Nat.lt_of_lt_of_le (by decide) ho.cofactor

#print axioms four_solutions
#print axioms five_solutions

end DecimalFixedPoint.Batch
