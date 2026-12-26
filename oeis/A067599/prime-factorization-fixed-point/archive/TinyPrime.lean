import TinyRange

/-! # Turning the cofactor table into bounds for genuine solutions -/

namespace DecimalFixedPoint.Tiny

open OeisA67599 Progression

variable {m q d : ℕ}

private theorem first : rows.all (fun x => decide
    (x.m = 2187 ∨ x.m = 2401 ∨ (50421 ≤ x.m ∧ 50410 ≤ x.h ∧ 12460 ≤ x.d))) = true := by
  decide +kernel

theorem small_first (hm : 2 ≤ m) (hl : 10*a m < m-10) (hu : m-10 ≤ 100*a m)
    (hd : fits m d) (hb : m-10 < 10^6) (hd₀ : 0 < d) :
    m = 2187 ∨ m = 2401 ∨ (50421 ≤ m ∧ 50410 ≤ period m ∧ 12460 ≤ d) := by
  obtain ⟨x,hx,rfl⟩ := lookup hm hl hu hd hb
  obtain ⟨_,_,_,_,_,_,_,hper,_⟩ := exact_row hx
  obtain ⟨i,hi⟩ := index hx hd₀ hd
  have hx₀ : x.d ≤ d := by omega
  have hf := of_decide_eq_true (List.all_eq_true.mp first x hx)
  rw [hper]
  exact hf.imp_right (fun h => h.imp_right (fun h' => ⟨h'.1,h'.2.1,h'.2.2.trans hx₀⟩))

theorem possibilities (hm : 2 ≤ m) (hq : Nat.Prime q) (hb : m-10 < 10^6)
    (hmax : ∀ p ∈ m.primeFactors, p < q) (ha : a (m*q) = m*q)
    (hd : (Nat.digits 10 q).length = d) (he : d ≤ 1000000) :
    m = 2187 ∨ m = 2401 ∨ (d,m-10,10*a m) ∈ exceptions := by
  have eq := (last_prime_iff hm hq hmax).mp ha
  obtain ⟨hl,hu⟩ := prefix_range hq eq
  rw [shift,hd] at eq
  have hd₀ : 0 < d := by
    rw [←hd]
    exact (Nat.lt_digits_length_iff (b:=10) (by decide) q).mpr hq.pos
  have hterm : term m d = q := by
    rw [term,←eq,Nat.mul_div_cancel_left _ (by omega : 0 < m-10)]
  exact narrow hm hb (by omega) (by omega) ⟨q,eq.symm⟩ hd₀ he (by rw [hterm];exact hq)

theorem reduced {m d c : ℕ} (ht : (d,m-10,c) ∈ exceptions)
    (hp : Nat.Prime ((c*10^d+1)/(m-10)))
    (h₀ : ¬Nat.Prime ((35730*10^262474+1)/83339)) :
    345812 ≤ d ∧ (d,m-10,c) ∈ exceptions.tail ∧
    (d < 581045 → m = 83349 ∨ m = 250047) := by
  rw [exceptions,List.mem_cons] at ht
  rcases ht with h | h
  · simp only [Prod.mk.injEq] at h
    rw [h.1,h.2.1,h.2.2] at hp
    exact (h₀ hp).elim
  refine ⟨?_,h,?_⟩ <;>
    simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h <;> omega

end DecimalFixedPoint.Tiny

