import RotationBox
import RotationSparse

/-! # A bound on every long prime in an arbitrary repeated word -/

namespace DecimalFixedPoint.Tiles
open OeisA67599

variable {p h i f W n b V : ℕ}

private theorem prime_lower (hp : p.Prime) (hl : 10<p) :
    10^((Nat.digits 10 p).length-1)<p := by
  have hh := (Nat.lt_digits_length_iff (b:=10) (k:=1) (by decide) p).mpr (by simpa using hl.le)
  have he := (Nat.lt_digits_length_iff (b:=10)
    (k:=(Nat.digits 10 p).length-1) (by decide) p).mp (by omega)
  apply lt_of_le_of_ne he
  intro ht
  have hd := hp.dvd_of_dvd_pow (show p ∣ 10^((Nat.digits 10 p).length-1) by rw [ht])
  exact (not_le.mpr hl) (Nat.le_of_dvd (by decide) hd)

private theorem read_length (hn : 2≤n) (ha : a n=n) (h₀ : ∀ j : ℕ, 9*n+1 ≠ 10^j)
    (hf : 0 < f) (hh : 0 < h) (hw : 10^(f-1)≤W) (hw' : W<10^f)
    (he : n=W*series f b)
    (hp : p.Prime) (hl : 10^f≤p) (ht : 10^h ≡ 1 [MOD p]) {c x : ℕ}
    (hc : 0 < c) (hc' : c≤10^f-1) (hcW : c*10^x ≡ W [MOD 10^f-1])
    (hd : shift p ∣ (10^f-1)*p+c) : (Nat.digits 10 p).length^2 ≤ 2*f*h := by
  let V := 10^f-1
  obtain ⟨A,hA⟩ := hd
  rw [mul_comm (shift p)] at hA
  have hAV : A ≤ V := by
    apply Nat.le_of_mul_le_mul_right _ (shift_pos p)
    rw [←hA]
    exact (Nat.add_le_add_left hc' _).trans
      (by rw [←Nat.mul_succ]; exact Nat.mul_le_mul_left _ (lt_shift p))
  have hpos : 0 < A := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at hA
    omega
  have hm (j : ℕ) (hv : (10^f-1)*p+c=c*10^j) : False := by
    have hp' := hp.coprime_iff_not_dvd.mpr (show ¬p ∣ c from
      fun d => (not_le_of_gt (show c<p by omega)) (Nat.le_of_dvd hc d))
    have hj : (10^f-1)*p=c*(10^j-1) := by
      rw [Nat.mul_sub,mul_one,←hv,Nat.add_sub_cancel]
    have hg := Nat.gcd_mul_left (10^f-1) p c
    rw [hj,mul_comm (10^f-1) c,Nat.gcd_mul_left,Nat.pow_sub_one_gcd_pow_sub_one,
      hp'.gcd_eq_one,mul_one] at hg
    exact no_sparse_turn hn ha h₀ hf (Nat.gcd_pos_of_pos_right _ hf) hw hw' he hc hg hcW
  have hten : 10<p := by
    have hx := Nat.pow_le_pow_right (by decide : 0 < 10) (show 1≤f from hf)
    rw [pow_one] at hx
    rcases eq_or_lt_of_le (hx.trans hl) with he|he
    · rw [←he] at hp
      exact False.elim ((by decide : ¬ Nat.Prime 10) hp)
    exact he
  apply Box.bound (a:=A) (c:=c)
  refine ⟨hf,hh,prime_lower hp hten,by unfold V at hAV;omega,by omega,?_,?_,?_,ht⟩
  · intro t hd
    have hlt : 10^t < shift p := calc
      10^t ≤ A*10^t := Nat.le_mul_of_pos_left _ hpos
      _ = c := hd
      _ < p := by omega
      _ < shift p := lt_shift p
    rw [shift] at hlt
    have hle := (Nat.pow_lt_pow_iff_right (by decide : 1<10)).mp hlt
    apply hm ((Nat.digits 10 p).length-t)
    rw [hA,←hd,mul_assoc,←pow_add,Nat.add_sub_of_le hle.le]
    rfl
  · intro t hd
    apply hm (t+(Nat.digits 10 p).length)
    rw [hA,←hd,mul_assoc,shift,←pow_add]
  change A*shift p ≡ c [MOD p]
  rw [←hA]
  simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left p (10^f-1))).add_right c

theorem width_at_order (hn : 2≤n) (ha : a n=n) (hf : 0 < f) (hh : 0 < h)
    (h₀ : ∀ j : ℕ, 9*n+1 ≠ 10^j) (hw : 10^(f-1)≤W) (hw' : W<10^f)
    (he : n=W*series f b) (hp : p.Prime) (hd : p ∣ n)
    (hl : 10^f≤p) (ht : 10^h ≡ 1 [MOD p]) :
    (Nat.digits 10 p).length^2 ≤ 2*f*h := by
  have hs : n < 10^(f*b) := by rw [he]; exact repeated_lt (by omega) b
  have hm : 10^(f*b) ∣ (10^f-1)*n+W := by
    refine ⟨W,?_⟩
    rw [he,←series_eq f b]
    ring
  obtain ⟨c,x,hc,hc',hx,hu'⟩ := read_entry hn ha hp.pos
    (prime_entry (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩)) hs ((Nat.one_le_pow (f-1) 10 (by decide)).trans hw) (by omega) hm
  exact read_length hn ha h₀ hf hh hw hw' he hp hl ht hc hc' hx hu'

end DecimalFixedPoint.Tiles
