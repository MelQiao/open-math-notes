import CycleScan
import CyclePrimes

/-! # Checking a complete list of divisors for a given period -/

namespace DecimalFixedPoint.ShortCycle

def excludes (h : ℕ) : Prop :=
  ∀ b : ℕ, b ∣ 10^h-1 → matchCode b h = false

def verify (h : ℕ) (l : List ℕ) : Bool :=
  decide (l.prod=10^h-1) && (l.all fun p => catalog.contains p) &&
    !visit (fun b => matchCode b h) l 1

theorem exclude (h : ℕ) (l : List ℕ) (he : verify h l = true) : excludes h := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    Bool.not_eq_true'] at he
  obtain ⟨⟨hprod,hgood⟩,hn⟩ := he
  intro b hb
  rw [← hprod] at hb
  by_contra! ht
  have hh : visit (fun b => matchCode b h) l 1 = true :=
    hit (fun p hp => in_catalog p (hgood _ hp)) hb (by simpa only [one_mul] using Bool.eq_true_of_not_eq_false ht)
  exact Bool.false_ne_true (hn.symm.trans hh)

end DecimalFixedPoint.ShortCycle
