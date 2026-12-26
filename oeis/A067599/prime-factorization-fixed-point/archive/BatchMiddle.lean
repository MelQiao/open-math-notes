import BatchLcm

/-! # A fourth moment bound for a whole block of arbitrary prime powers -/

namespace DecimalFixedPoint.Batch.Cut

variable {c : Cut} {R V I b C G T B N u v : ℕ} {z : Fin 4 → ℕ}

def Selected (c : Cut) (R V G u : ℕ) (t : Fin 4 → ℕ) :=
  Walk (c.indices u) (c.factor R V u) G 4 1 t

theorem recover (hu : c.At R V I b C u) (hv : c.At R V I b C v)
    (hV : 0 < V) (hg : 0 < G) (hb : G < b) (ht : 0 < T) (hs : T * G^3 ≤ b^4)
    (su : c.Selected R V G u z) (sv : c.Selected R V G v z)
    (hr : c.label R V u hV = c.label R V v hV) (he : c.start u / T = c.start v / T) :
    u = v := by
  unfold Selected at su sv
  have hp (j) : c.factor R V u (z j) = c.factor R V v (z j) := by
    rw [hu.read_factor hV (su.allowed j), hv.read_factor hV (sv.allowed j), hr]
  have h₀ : c.start u = c.start v := by
    rcases le_total (c.start u) (c.start v) with h|h
    · exact su.origin hu.window (hg.trans hb) hg ht hs
        (fun j => by rw [hp]; exact hv.window.term _ (sv.allowed j)) he h
    · exact (sv.origin hv.window (hg.trans hb) hg ht hs
        (fun j => by rw [← hp]; exact hu.window.term _ (su.allowed j)) he.symm h).symm
  have ha (i : ℕ) : c.value R v i = c.value R u i := by rw [value,value,h₀]
  obtain ⟨_,hR,cu⟩ := hu.suffix
  obtain ⟨_,_,cv⟩ := hv.suffix
  simp only [ha] at cv
  have hn : c.value R u (z 0) ≠ c.value R u (z 1) := by
    intro h
    exact su.distinct hu.window hb (Nat.mul_left_cancel ((Nat.zero_le _).trans_lt hR)
      (Nat.add_left_cancel h))
  exact shared_factor hn (cu _ (su.allowed 0)) (cu _ (su.allowed 1))
    (cv _ (sv.allowed 0)) (cv _ (sv.allowed 1))

/-- Count a separate fourth power for every suffix u. The loss covers
all indices with overly large common factors, even after three choices. -/
theorem fourth (U : Finset ℕ)
    (ha : ∀ u ∈ U, c.At R V I b C u)
    (hV : 0 < V) (hc : 0 < C) (hg : 0 < G) (hb : G < b)
    (ht : 0 < T) (hs : T * G^3 ≤ b^4) (hr : R ≤ B*T)
    (hn : ∀ p : ℕ, 0 < p → p ≤ C^4 → p.divisors.card ≤ N) :
    (∑ u ∈ U, ((c.indices u).card - loss I G N)^4) ≤ V^2 * (I^4 * B) := by
  classical
  let L (u : U) := (c.indices u).card - loss I G N
  have hw (u : U) :
      ∃ f : (Fin 4 → Fin (L u)) → (Fin 4 → ℕ), Function.Injective f ∧
        ∀ a, c.Selected R V G u (f a) := by
    exact (ha u u.property).window.walks (hg.trans hb) hc (Nat.zero_lt_succ 0)
      (fun p hp hp' => hn p hp (by simpa using hp'))
  choose f hf hsel using hw
  let S := (u : U) × (Fin 4 → Fin (L u))
  have h₁ (u : U) (a : Fin 4 → Fin (L u)) (j : Fin 4) : f u a j < I :=
    (ha u u.property).window.index _ (Walk.allowed (hsel u a) j)
  have h₂ (u : U) : c.start u / T < B :=
    (Nat.div_lt_iff_lt_mul ht).mpr ((ha u u.property).small.trans_le hr)
  let enc : S → (Fin V × Fin V) × (Fin 4 → Fin I) × Fin B := fun ⟨u,a⟩ =>
    (c.label R V u hV,fun j => ⟨f u a j,h₁ u a j⟩,⟨c.start u / T,h₂ u⟩)
  have hinj : Function.Injective enc := by
    rintro ⟨u,a⟩ ⟨v,d⟩ he
    have hi : f u a = f v d := funext (fun j =>
      congrArg (fun t => ((t.2.1 j) : Fin I).val) he)
    have hl : c.label R V u hV = c.label R V v hV := congrArg Prod.fst he
    have he' : c.start u / T = c.start v / T :=
      congrArg (fun t => (t.2.2 : Fin B).val) he
    have hu : u = v := Subtype.ext (recover (ha u u.property) (ha v v.property)
      hV hg hb ht hs (hsel u a) (hi.symm ▸ hsel v d) hl he')
    subst v
    rw [hf _ hi]
  rw [← Finset.sum_attach U (fun u => ((c.indices u).card - loss I G N)^4), Finset.attach_eq_univ]
  simpa only [S,L,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,pow_two] using Fintype.card_le_of_injective enc hinj

#print axioms fourth

end DecimalFixedPoint.Batch.Cut

