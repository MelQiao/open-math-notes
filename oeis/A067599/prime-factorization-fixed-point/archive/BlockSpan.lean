import Weight

/-! # Adding up the lengths of prime blocks in a specified interval of digits -/

namespace DecimalFixedPoint.BlockSpan
open OeisA67599

variable {m t l C p M : ℕ} {ps : List ℕ}

def size (m p : ℕ) := (Nat.digits 10 p).length+(Nat.digits 10 (m.factorization p)).length

def span (m : ℕ) (ps : List ℕ) := (ps.map (size m)).sum

def read (m : ℕ) (ps : List ℕ) (M : ℕ) :=
  (ps.flatMap fun p => [p,m.factorization p]).foldl concatenateNats M

private theorem tail (m : ℕ) (ps : List ℕ) (M : ℕ) :
    ∃ S, S<10^span m ps ∧ read m ps M=M*10^span m ps+S := by
  induction ps generalizing M with
  | nil => exact ⟨0,by simp [span],by simp [span,read]⟩
  | cons p ps ih =>
    let v := m.factorization p
    obtain ⟨S,hS,he⟩ := ih (concatenateNats (concatenateNats M p) v)
    have hr : read m (p::ps) M=read m ps (concatenateNats (concatenateNats M p) v) := by
      simp [read,v]
    rw [hr,he,show span m (p::ps)=size m p+span m ps by simp [span],size,pow_add,pow_add]
    refine ⟨(p*shift v+v)*10^span m ps+S,?_,?_⟩
    · have h := concat_lt p v
      change p*shift v+v < _ at h
      have h₁ := Nat.mul_le_mul_right (shift v) (lt_shift p)
      have h₂ := Nat.mul_le_mul_right (10^span m ps) (h.trans_le h₁)
      rw [Nat.succ_mul] at h₂
      change _ < shift p*shift v*_
      omega
    change ((M*shift p+p)*shift v+v)*_+_=_*(shift p*shift v*_)+_
    ring

private theorem position (h : a m=read m (p::ps) M) :
    ∃ S, S<10^((Nat.digits 10 (m.factorization p)).length+span m ps) ∧
      a m=(M*shift p+p)*10^((Nat.digits 10 (m.factorization p)).length+span m ps)+S := by
  let v := m.factorization p
  obtain ⟨S,hS,he⟩ := tail m ps (concatenateNats (concatenateNats M p) v)
  have hr : read m (p::ps) M=read m ps (concatenateNats (concatenateNats M p) v) := by
    simp [read,v]
  rw [h,hr,he,pow_add]
  refine ⟨v*10^span m ps+S,?_,?_⟩
  · have h₁ := Nat.mul_le_mul_right (10^span m ps) (lt_shift v)
    rw [Nat.succ_mul] at h₁
    change _ < shift v*_
    omega
  change ((M*shift p+p)*shift v+v)*_+_=_*(shift v*_)+_
  ring

def portion (t l C x : ℕ) := min (t-l-2*C) (x-l-C)

private theorem charge {f : ℕ → ℕ} (h : a m=read m ps M)
    (hd : ps.Nodup) (hmem : ∀ p ∈ ps, p ∈ m.primeFactors)
    (hb : ∀ p ∈ m.primeFactors, size m p ≤ C)
    (hf : ∀ p ∈ m.primeFactors, ∀ P x S, S<10^x → a m=(P*shift p+p)*10^x+S →
      l≤x → (Nat.digits 10 p).length+x≤t → size m p ≤ f p) :
    portion t l C (span m ps) ≤ ∑ p ∈ ps.toFinset, f p := by
  induction ps generalizing M with
  | nil => simp [portion,span]
  | cons p ps ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
    have hp := hmem p List.mem_cons_self
    have hw := hb p hp
    have ht := ih (M:=concatenateNats (concatenateNats M p) (m.factorization p))
      (by simpa [read] using h) hd (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hn),
      show span m (p::ps)=size m p+span m ps by simp [span]]
    unfold portion at ht ⊢
    by_cases h₀ : l ≤ span m ps ∧ size m p+span m ps≤t
    · obtain ⟨S,hS,hA⟩ := position h
      have h₁ := hf p hp _ _ _ hS hA (by omega) (by unfold size at h₀;omega)
      omega
    omega

theorem cover (hm : 2 ≤ m) (hl : 10^t ≤ a m*10^C) {f : ℕ → ℕ}
    (hb : ∀ p ∈ m.primeFactors, size m p ≤ C)
    (hf : ∀ p ∈ m.primeFactors, ∀ P x S, S<10^x → a m=(P*shift p+p)*10^x+S →
      l≤x → (Nat.digits 10 p).length+x≤t → size m p ≤ f p) :
    t ≤ l+2*C+∑ p ∈ m.primeFactors, f p := by
  let ps := m.primeFactorsList.dedup
  have h : a m=read m ps 0 := by
    simp [a,read,ps,not_lt.mpr hm,Nat.primeFactorsList_count_eq]
  have hs : ps.toFinset=m.primeFactors := by
    ext p
    simp only [ps,Nat.primeFactors,List.mem_toFinset,List.mem_dedup]
  have hh := charge h (List.nodup_dedup _) (fun p hp => hs ▸ List.mem_toFinset.mpr hp) hb hf
  rw [hs,portion] at hh
  obtain ⟨S,hS,hA⟩ := tail m ps 0
  rw [h,hA,zero_mul,zero_add] at hl
  have h₁ := hl.trans_lt (Nat.mul_lt_mul_of_pos_right hS (by positivity : 0<10^C))
  rw [← pow_add] at h₁
  have h₂ := (Nat.pow_lt_pow_iff_right (by decide : 1<10)).mp h₁
  omega

end DecimalFixedPoint.BlockSpan
