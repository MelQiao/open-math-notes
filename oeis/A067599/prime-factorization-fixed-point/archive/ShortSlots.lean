import ShortTail
import CycleCapacity

/-! # Reading the digit after a singleton rules out a leading zero -/

namespace DecimalFixedPoint.ShortPeriod

open OeisA67599 Progression

variable {m h V w k t p q : ℕ}

private theorem suffix (m : ℕ) (l : List ℕ) (z : ℕ) (hl : ∀ p ∈ l, 0 < p) :
    ∃ x S, S < 10^x ∧ (x=0 ∨ 10^x ≤ 10*S) ∧
      (l.flatMap (fun p => [p,m.primeFactorsList.count p])).foldl concatenateNats z =
        z*10^x+S := by
  cases l with
  | nil => exact ⟨0,0,by decide,.inl rfl,by simp⟩
  | cons p l =>
    have hp := hl p List.mem_cons_self
    let r := m.primeFactorsList.count p :: l.flatMap (fun q => [q,m.primeFactorsList.count q])
    obtain ⟨i,S,hS,he⟩ := suffix_digits r (concatenateNats z p)
    refine ⟨(Nat.digits 10 p).length+i,p*10^i+S,?_,.inr ?_,?_⟩
    · rw [pow_add]
      have h₁ := Nat.mul_le_mul_right (10^i) (show p+1 ≤ shift p from lt_shift p)
      rw [add_mul,one_mul,shift] at h₁
      omega
    · rw [pow_add]
      have h₁ := Nat.mul_le_mul_right (10^i) (shift_le hp)
      rw [shift,mul_assoc 10 p] at h₁
      omega
    change r.foldl _ (concatenateNats z p)=_
    rw [he,concatenateNats,pow_add]
    ring

private theorem place {n : ℕ} (hn : 2 ≤ n) (hp : p ∈ n.primeFactors) (hv : n.factorization p=1) :
    ∃ M x S, S < 10^x ∧ (x=0 ∨ 10^x ≤ 10*S) ∧ a n=(M*shift (10*p+1)+(10*p+1))*10^x+S := by
  obtain ⟨l,r,he⟩ := List.append_of_mem (List.mem_dedup.mpr
    (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp))
  let u := (l.flatMap fun q => [q,n.primeFactorsList.count q]).foldl concatenateNats 0
  have hp' := (Nat.prime_of_mem_primeFactors hp).pos
  let i := (Nat.digits 10 p).length
  have hg : 10^i ≤ 10*p+1 := by
    have h := shift_le hp'
    unfold shift at h
    exact h.trans (by omega)
  have ht : shift (10*p+1)=shift p*10 := by
    have hx := (Nat.lt_digits_length_iff (b:=10) (k:=i) (by decide) (10*p+1)).mpr hg
    have hz := (Nat.digits_length_le_iff (b:=10) (k:=i+1) (by decide) (10*p+1)).mpr
      (by
        rw [pow_succ]
        have : p < 10^i := lt_shift p
        omega)
    rw [shift,show (Nat.digits 10 (10*p+1)).length=i+1 by omega,pow_succ]
    rfl
  refine ⟨u,?_⟩
  simp only [a,if_neg (not_lt.mpr hn),he]
  rw [List.flatMap_append,List.foldl_append,
    List.flatMap_cons,List.foldl_append,List.foldl_cons,List.foldl_cons,List.foldl_nil,
    Nat.primeFactorsList_count_eq,hv]
  change ∃ x S, S < 10^x ∧ (x=0 ∨ 10^x ≤ 10*S) ∧ List.foldl _ (concatenateNats (concatenateNats u p) 1) _=_
  have hu : concatenateNats (concatenateNats u p) 1=u*shift (10*p+1)+(10*p+1) := by
    change (u*shift p+p)*shift 1+1=_
    rw [ht,shift_digit (by decide : 0 < 1) (by decide)]
    ring
  rw [hu]
  apply suffix
  intro q hq
  have hm : q ∈ n.primeFactorsList.dedup := by
    rw [he,List.mem_append]
    exact .inr (List.mem_cons_of_mem _ hq)
  exact (Nat.prime_of_mem_primeFactors (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr
    (List.mem_dedup.mp hm))).pos

theorem Data.singleton (H : Data m h V w k t) (hp : p ∈ Triples.singles m) :
    ∃ c ∈ ends V k, shift (10*p+1) ∣ V*(10*p+1)+c := by
  obtain ⟨hp,hv⟩ := Finset.mem_filter.mp hp
  obtain ⟨P,x,S,hS,hx,he⟩ := place H.hm hp hv
  have hs : (10*p+1)*10^x ≤ a m :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ (P*shift (10*p+1)))).trans (by omega)
  have hi := Nat.mul_le_mul_right (10^x) (shift_le (show 0 < 10*p+1 by omega))
  rw [mul_assoc 10] at hi
  have h₀ : shift (10*p+1)*10^x ∣ V*a m+k := by
    rw [shift,← pow_add] at hi ⊢
    exact H.divides (hi.trans (Nat.mul_le_mul_left _ hs))
  obtain ⟨_,_,_,hk,hk',_⟩ := entry H.row
  obtain ⟨u,c,_,_,_,hc,hh⟩ := extract (E:=0) he hS hk (by simpa using h₀)
  have hd : shift (10*p+1) ∣ V*(10*p+1)+c := ⟨u,by rw [mul_comm _ u];omega⟩
  have hc' : c ≤ V := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 10^x)
    have ht := Nat.mul_le_mul_left V hS
    rw [Nat.mul_succ] at ht
    omega
  refine ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (show c < V+1 by omega),?_,?_⟩,hd⟩
  · rcases hx with hx|hx
    · left
      rw [hx,pow_zero] at hc hS
      rw [show S=0 by omega,mul_zero,zero_add,mul_one] at hc
      exact hc
    right
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 10^x)
    rw [mul_assoc 10,hc]
    have := Nat.mul_le_mul_left V hx
    rw [mul_left_comm V 10] at this
    omega
  have ht := H.all_large _ hp
  have hu := (Nat.lt_digits_length_iff (b:=10) (k:=1) (by decide) (10*p+1)).mpr
    (show 10^1 ≤ 10*p+1 by omega)
  have hm : 100 ∣ shift (10*p+1) := pow_dvd_pow 10
    (show 2 ≤ (Nat.digits 10 (10*p+1)).length from hu)
  exact last_digit (Nat.prime_of_mem_primeFactors hp) ht (hm.trans hd)

theorem Data.capacity (H : Data m h V w k t) (hmax : ∀ p ∈ m.primeFactors, p ≤ q) :
    (Triples.singles m).card ≤ ((Nat.digits 10 q).length-2)*(ends V k).card := by
  let i := (Nat.digits 10 q).length
  have hc (p : ℕ) (hp : p ∈ Triples.singles m) := H.singleton hp
  choose! C hC hd using hc
  let g := fun p => ((Nat.digits 10 (10*p+1)).length,C p)
  have hm : Set.MapsTo g ↑(Triples.singles m) ↑(Finset.Icc 4 (i+1) ×ˢ ends V k) := by
    intro p hp
    have hh := (Finset.mem_filter.mp hp).1
    have h₀ := H.all_large p hh
    have h₁ := (hmax _ hh).trans_lt (lt_shift q)
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,hC p hp⟩
    · exact (Nat.lt_digits_length_iff (b:=10) (k:=3) (by decide) (10*p+1)).mpr (by omega)
    apply (Nat.digits_length_le_iff (b:=10) (by decide) _).mpr
    rw [pow_succ,show 10^i=shift q by rfl]
    omega
  have hg : Set.InjOn g ↑(Triples.singles m) := by
    intro p hp r hr he
    obtain ⟨hi,hc⟩ := Prod.mk.inj he
    have hd₀ := hd p hp
    rw [hc] at hd₀
    have := Triples.same_digits (entry H.row).2.2.2.2.2 hi hd₀ (hd r hr)
    omega
  have hu := Finset.card_le_card_of_injOn g hm hg
  rw [Finset.card_product,Nat.card_Icc,show i+1+1-4=i-2 by omega] at hu
  exact hu

end DecimalFixedPoint.ShortPeriod
