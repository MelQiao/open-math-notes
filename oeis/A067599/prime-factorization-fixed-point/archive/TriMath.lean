import TriData
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Soundness of the arithmetic certificates for each progression
-/

namespace DecimalFixedPoint.Tri

theorem order_sound {b h : ℕ} {ps : List ℕ} (hc : checkOrder b h ps = true) :
    orderOf (10 : ZMod b) = h := by
  rw [checkOrder,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨⟨hh,hl,hps,he⟩,hcheck⟩ := hc
  have iff (k : ℕ) : (10 : ZMod b)^k = 1 ↔ 10^k ≡ 1 [MOD b] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp
  apply orderOf_eq_of_pow_and_pow_div_prime hh
  · rw [powMod_eq _ _ _ _ hl] at he
    exact (iff h).mpr he
  intro p hp hd
  rw [← hps] at hd
  obtain ⟨q,hq,hdiv⟩ := (Nat.prime_iff.mp hp).dvd_prod_iff.mp hd
  have hc' := hcheck q hq
  rw [Bool.and_eq_true,primeTest_iff,decide_eq_true_eq] at hc'
  have heq := (Nat.prime_dvd_prime_iff_eq hp hc'.1.1).mp hdiv
  subst q
  have hn := hc'.2
  rw [powMod_eq _ _ _ _ ((Nat.div_le_self h p).trans_lt hl)] at hn
  exact fun hs => hn ((iff _).mp hs)

theorem divisible_sound {b c d : ℕ} (h : divisible b c d = true) : b ∣ c*10^d+1 := by
  rw [divisible,decide_eq_true_eq] at h
  have hd := ((powMod_modEq b 10 9 d h.1).mul_left c).add_right 1
  exact (hd.dvd_iff (dvd_refl b)).mp (Nat.dvd_of_mod_eq_zero h.2)

private theorem proper_not_prime {b c d f : ℕ} (hf : 1 < f) (hd : 40 ≤ d)
    (hle : b*f ≤ c*10^40) (hdiv : b*f ∣ c*10^d+1) :
    ¬Nat.Prime ((c*10^d+1)/b) := by
  have hb := dvd_trans (dvd_mul_right b f) hdiv
  have hq := (Nat.dvd_div_iff_mul_dvd hb).mpr hdiv
  have hlt : f < (c*10^d+1)/b := by
    apply Nat.lt_of_mul_lt_mul_left (a := b)
    rw [Nat.mul_div_cancel' hb]
    exact Nat.lt_succ_of_le (hle.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < 10) hd)))
  intro hp
  rcases hp.eq_one_or_self_of_dvd _ hq with h | h <;> omega

theorem short_bound {b c h d t : ℕ} {fs : List ℕ} (hb : short b c h d fs = true)
    (hp : Nat.Prime ((c*10^(d+h*t)+1)/b)) : 158993 ≤ d+h*t := by
  induction fs generalizing d t with
  | nil =>
    rw [short,decide_eq_true_eq] at hb
    omega
  | cons f fs ih =>
    rw [short,Bool.and_eq_true] at hb
    cases t with
    | zero =>
      simp only [mul_zero,add_zero] at hp
      have hf := hb.1
      rw [proper,Bool.and_eq_true,decide_eq_true_eq] at hf
      exact (proper_not_prime hf.1.1 hf.1.2.1 hf.1.2.2 (divisible_sound hf.2) hp).elim
    | succ t =>
      have he : d+h*(t+1) = d+h+h*t := by ring
      rw [he] at hp ⊢
      exact ih hb.2 hp

theorem all_composite {b c h d f : ℕ} (hf : proper b c d f = true)
    (he : powMod (b*f) 10 9 h = 1%(b*f)) (hh : h < 16^9) (t : ℕ) :
    ¬Nat.Prime ((c*10^(d+h*t)+1)/b) := by
  rw [proper,Bool.and_eq_true,decide_eq_true_eq] at hf
  rw [powMod_eq _ _ _ _ hh] at he
  have hpow : 10^h ≡ 1 [MOD b*f] := he
  have hs := (hpow.pow t).mul_left (10^d)
  rw [← pow_mul,← pow_add,one_pow,mul_one] at hs
  have hd := (hs.mul_left c).add_right 1
  exact proper_not_prime hf.1.1 (by have := hf.1.2.1; omega) hf.1.2.2
    ((hd.dvd_iff (dvd_refl _)).mpr (divisible_sound hf.2))

structure Certified (x : Family) : Prop where
  left : x.p.Prime
  right : x.r.Prime
  lt : x.p < x.r
  limit : x.r < 100000
  ulo : 1 ≤ x.u
  uhi : x.u ≤ 12
  vlo : 2 ≤ x.v
  vhi : x.v ≤ 7
  rep : 2 ≤ x.u ∨ 3 ≤ x.v
  lo : x.c+10 < x.m
  hi : x.m-10 ≤ 10*x.c
  first : 40 ≤ x.d
  width : x.d ≤ x.h
  fits : x.m-10 ∣ x.c*10^x.d+1
  period : orderOf (10 : ZMod (x.m-10)) = x.h

theorem Record.sound {w : Record} (h : w.valid = true) :
    Certified w.x ∧ (∀ t, (w.x.term t).Prime → w.f = 0 ∧ 158993 ≤ w.x.d+w.x.h*t) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,primeTest_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨hp,_⟩,⟨hr,_⟩⟩,⟨hl,hlim,hu,hu',hv,hv',hrp,hlo,hhi,hd,hh⟩⟩,hdiv⟩,hord⟩,he⟩ := h
  refine ⟨⟨hp,hr,hl,hlim,hu,hu',hv,hv',hrp,hlo,hhi,hd,hh,
    divisible_sound hdiv,order_sound hord⟩,?_⟩
  intro t ht
  split at he
  · exact ⟨by assumption,short_bound he ht⟩
  rw [Bool.and_eq_true,decide_eq_true_eq] at he
  rw [checkOrder,Bool.and_eq_true,decide_eq_true_eq] at hord
  exact (all_composite he.1 he.2 hord.1.2.1 t ht).elim

end DecimalFixedPoint.Tri
