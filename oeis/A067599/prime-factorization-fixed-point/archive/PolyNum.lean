import PolyDen

/-! # The numerator polynomial and its length -/

namespace DecimalFixedPoint.PolyTail

noncomputable section

open Polynomial

variable {l : List Block} {i : Block} {Y : ℕ}

def word (i : Block) : ℝ[X] := C 10*num i + C (10*(i.c:ℝ))

theorem Fit.word_cap (h : Fit Y i) : Cap (word i) (120*(i.h:ℝ)*i.w) := by
  have hw : 1 ≤ (i.w:ℝ) := by exact_mod_cast (show 1 ≤ i.w from h.2)
  have hc : (i.c:ℝ) ≤ i.h := by exact_mod_cast h.1.hc
  have h₁ := le_mul_of_one_le_right (Nat.cast_nonneg i.h : (0:ℝ) ≤ i.h) hw
  have ht : Cap (C (10:ℝ)) 10 := by simpa using Cap.nat 10
  rw [word,map_mul]
  apply ((ht.mul h.num_cap).add (ht.mul (Cap.nat i.c))).raise
  linarith only [hc,h₁]

theorem Fit.coefficients (h : Fit Y i) :
    10*(i.c:ℝ)*i.w*(entry i).u = 10*i.a*i.w ∧
    10*(i.c:ℝ)*i.w*((entry i).u*(entry i).r+1/(entry i).w) = 100*i.b+10*i.c ∧
    10*(i.c:ℝ)*i.w*(1/(entry i).w) = 10*i.c := by
  have ha : (0:ℝ) < i.a := by exact_mod_cast h.1.top
  have hw : (0:ℝ) < i.w := by exact_mod_cast h.2
  have hc : (0:ℝ) < i.c := by exact_mod_cast h.1.bot
  simp only [entry]
  constructor
  · field_simp
  constructor <;> field_simp
  ring

theorem Fit.word_eq (h : Fit Y i) (l : List Entry) :
    C (10*(i.c:ℝ)*i.w)*bits (entry i::l) =
      word i*X^l.length + C (10*(i.c:ℝ))*bits l := by
  obtain ⟨ha,hb,hc⟩ := h.coefficients
  rw [bits,mul_add,mul_add,← mul_assoc,← map_mul,ha,
    ← mul_assoc _ (C ((entry i).u*(entry i).r+_)),← map_mul,hb,← mul_assoc _ (C (1/_)),
    ← map_mul,hc]
  simp only [word,num,map_add,map_mul,map_ofNat,pow_succ]
  ring

theorem Ready.bits_cap (h : Ready Y l) :
    Cap (C ((scale l:ℝ)*widths l)*bits (entries l)) (12*l.length*(budget 10 l:ℝ)) := by
  induction l with
  | nil =>
    have he : entries [] = [] := rfl
    simpa only [he,bits,mul_zero,List.length_nil,Nat.cast_zero,zero_mul] using Cap.zero
  | cons i l ih =>
    have hf := h.head
    have hw : 1 ≤ (i.w:ℝ) := by exact_mod_cast (show 1 ≤ i.w from hf.2)
    have hc : (i.c:ℝ) ≤ i.h := by exact_mod_cast hf.1.hc
    have hu := le_mul_of_one_le_right (Nat.cast_nonneg i.h : (0:ℝ) ≤ i.h) hw
    have hc₀ : Cap (C (10*(i.c:ℝ))) (10*i.h*i.w) := by
      have ht : Cap (C (10:ℝ)) 10 := by simpa using Cap.nat 10
      rw [map_mul]
      exact (ht.mul (Cap.nat _)).raise (by linarith only [hc,hu])
    have hs : Cap (C ((scale l:ℝ)*widths l)) (budget 10 l:ℝ) := by
      rw [map_mul]
      exact ((Cap.nat _).mul (Cap.nat _)).raise (by exact_mod_cast h.tail.tight)
    have he : (scale (i::l):ℝ)*widths (i::l) =
        (scale l*widths l:ℝ)*(10*(i.c:ℝ)*i.w) := by
      rw [scale_cons,widths_cons]
      push_cast
      ring
    rw [he,map_mul,entries_cons,mul_assoc,hf.word_eq,mul_add,entries_length,
      mul_left_comm _ (C (10*(i.c:ℝ))),List.length_cons,budget_cons]
    push_cast
    have hp := (hs.mul (hf.word_cap.mul (Cap.pow l.length))).add (hc₀.mul (ih h.tail))
    apply hp.raise
    exact le_of_eq (by ring)

theorem Ready.code_cap (h : Ready Y l) (A : ℕ) :
    Cap (C ((scale l:ℝ)*widths l)*code A (entries l)) ((A+12*l.length:ℕ)*(budget 10 l:ℝ)) := by
  have hs : Cap (C ((scale l:ℝ)*widths l)) (budget 10 l:ℝ) := by
    rw [map_mul]
    exact ((Cap.nat _).mul (Cap.nat _)).raise (by exact_mod_cast h.tight)
  rw [code,mul_add,entries_length]
  apply ((hs.mul ((Cap.nat A).mul (Cap.pow l.length))).add h.bits_cap).raise
  push_cast
  exact le_of_eq (by ring)

end

end DecimalFixedPoint.PolyTail

