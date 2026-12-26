import PairMarks

/-! # The intervals occupied by the primes with exponent one -/

namespace DecimalFixedPoint.Marks

open OeisA67599 Length

abbrev len (n : ℕ) := (Nat.digits 10 n).length

/-- u p is the position of the exponent immediately after p. -/
structure Layout (n : ℕ) (S : Finset ℕ) (u : ℕ → ℕ) : Prop where
  fits : ∀ p ∈ S, u p + len p < len n
  start : ∀ p ∈ S, atPos n (u p) = 1
  read : ∀ p ∈ S, ∀ i, i + 1 < len p → atPos n (u p + 1 + i) = atPos p i
  sep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → u p + len p < u q ∨ u q + len q < u p

variable {n x y p : ℕ} {S : Finset ℕ} {u : ℕ → ℕ}

theorem len_join (x y : ℕ) : len (concatenateNats x y) = len y + len x := by
  unfold len
  rw [Progression.join_digits,List.length_append]

private theorem Layout.shifted (h : Layout x S u) (y : ℕ) :
    Layout (concatenateNats x y) S (fun p => len y + u p) := by
  constructor
  · intro p hp
    rw [len_join,add_assoc]
    exact Nat.add_lt_add_left (h.fits p hp) _
  · intro p hp
    exact (cut x y (u p)).trans (h.start p hp)
  · intro p hp i hi
    rw [add_assoc (len y),add_assoc (len y)]
    exact (cut x y _).trans (h.read p hp i hi)
  · intro p hp q hq hn
    have := h.sep p hp q hq hn
    omega

private theorem Layout.extend (h : Layout x S u) (hp : p.Prime) (hn : p ∉ S) :
    ∃ v, Layout (concatenateNats x (concatenateNats p 1)) (insert p S) v := by
  let w := concatenateNats p 1
  have hw : len w = 1 + len p := by rw [len_join]; rfl
  have hw' : atPos w 0 = 1 := by
    have hx := prime_end hp
    have he : w = p*10+1 := rfl
    unfold atPos bit
    rw [he,pow_zero,Nat.div_one]
    split <;> omega
  have hpos : 0 < len p := (Nat.lt_digits_length_iff (b:=10) (k:=0) (by decide) p).mpr hp.pos
  have hs := h.shifted w
  let v := fun q => if q=p then 0 else len w + u q
  have vp : v p = 0 := if_pos rfl
  have ve (q : ℕ) (hq : q ∈ S) : v q = len w + u q :=
    if_neg (by intro hx;exact hn (hx ▸ hq))
  refine ⟨v,?_⟩
  change Layout (concatenateNats x w) (insert p S) v
  constructor
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl|h'
    · rw [len_join,vp,hw]
      omega
    rw [ve q h']
    exact hs.fits q h'
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl|h'
    · rw [vp]
      exact (right (by change 0+2 ≤ len w;omega)).trans hw'
    rw [ve q h']
    exact hs.start q h'
  · intro q hq i hi
    rcases Finset.mem_insert.mp hq with rfl|h'
    · rw [vp,zero_add]
      exact (right (by change 1+i+2 ≤ len w;omega)).trans (cut _ 1 i)
    rw [ve q h']
    exact hs.read q h' i hi
  intro q hq r hr hne
  rcases Finset.mem_insert.mp hq with rfl|hq' <;>
    rcases Finset.mem_insert.mp hr with rfl|hr'
  · contradiction
  · rw [vp,ve _ hr'];omega
  · rw [vp,ve _ hq'];omega
  rw [ve _ hq',ve _ hr']
  exact hs.sep _ hq' _ hr' hne

private theorem build (hn : 2 ≤ n) (l : List ℕ) (hl : ∀ p ∈ l, p ∈ n.primeFactors)
    (hd : l.Nodup) :
    ∃ u, Layout ((l.flatMap fun p => [p,n.factorization p]).foldl concatenateNats 0)
      (l.toFinset.filter fun p => n.factorization p < 2) u := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ => 0,?_⟩
    constructor <;> simp
  | append_singleton l p ih =>
    obtain ⟨u,h⟩ := ih (fun r hr => hl r (by simp [hr])) (List.nodup_append.mp hd).1
    have hp := hl p (by simp)
    have he : p ∉ l := fun hm => (List.nodup_append.mp hd).2.2 p hm p (by simp) rfl
    have hx (a b c : ℕ) : concatenateNats (concatenateNats a b) c =
        concatenateNats a (concatenateNats b c) := by
      rw [← Nat.digits_inj_iff (b:=10)]
      simp only [Progression.join_digits,List.append_assoc]
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.foldl_append,List.foldl_cons,List.foldl_nil,hx,List.toFinset_append,
      List.toFinset_cons,List.toFinset_nil,Finset.union_comm,Finset.insert_union,Finset.empty_union,
      Finset.filter_insert]
    split
    · rw [show n.factorization p = 1 by have := exponent_pos hn hp;omega]
      exact h.extend (Nat.prime_of_mem_primeFactors hp) (by simp [he])
    exact ⟨_,h.shifted _⟩

theorem layout (hn : 2 ≤ n) (ha : a n = n) : ∃ u, Layout n (once n) u := by
  have ht := build hn n.primeFactorsList.dedup (fun p hp =>
    Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (List.mem_dedup.mp hp)) (List.nodup_dedup _)
  have he : (n.primeFactorsList.dedup.flatMap fun p => [p,n.factorization p]).foldl
      concatenateNats 0 = n := by
    simpa only [a,if_neg (not_lt.mpr hn),Nat.primeFactorsList_count_eq] using ha
  have hf : n.primeFactorsList.dedup.toFinset = n.primeFactors := by
    ext p
    rw [List.mem_toFinset,Nat.mem_primeFactors_iff_mem_primeFactorsList,List.mem_dedup]
  rw [he,hf] at ht
  exact ht

end DecimalFixedPoint.Marks
