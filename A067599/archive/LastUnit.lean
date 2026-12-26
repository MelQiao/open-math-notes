import LastStrip
import LowWord

/-! # Short descriptions whose denominator is prime to ten -/

namespace DecimalFixedPoint.Affine

open OeisA67599

variable {M r q c u L W f t l S : ℕ} {b : ℤ}

theorem offset_unit (hq : q.Prime) (hq' : 10 < q) (hc : c.Coprime 10)
    (h : (c:ℤ)*q=(u:ℤ)*shift q+b) : b.natAbs.Coprime 10 := by
  have hp : q.Coprime 10 := hq.coprime_iff_not_dvd.mpr
    (fun hd => hq'.not_ge (Nat.le_of_dvd (by decide) hd))
  apply Nat.coprime_of_dvd'
  intro d _ hx hy
  have hs : d ∣ shift q := hy.trans (Tail.shift_dvd hq.pos)
  have h₁ : (d:ℤ) ∣ b := Int.natAbs_dvd_natAbs.mp (by simpa using hx)
  have h₂ : d ∣ c*q := by
    rw [← Int.natCast_dvd_natCast,Int.natCast_mul,h]
    exact dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hs) _) h₁
  exact (hc.mul_left hp) ▸ Nat.dvd_gcd h₂ hy

theorem last_unit (hm : 2 ≤ M) (hr : r.Prime) (hq : q.Prime) (hrq : r < q)
    (hb : ∀ p ∈ M.primeFactors, p < r) (ha : a (M*r*q)=M*r*q)
    (hc : c.Coprime 10) (h : (c:ℤ)*q=(u:ℤ)*shift q+b)
    (hu : 0<u) (hu' : u ≤ L) (hb' : b.natAbs ≤ L) :
    shift r ≤ 20*(M*L)^2 := by
  by_contra! hbig
  obtain ⟨hg,hA,lo,_⟩ := last_two_info hm hr hq hrq hb ha
  have hd : M*q-100*shift q ∣ M+10*shift q*(10*M*a M*shift r+(M+100)) := by
    refine ⟨M*r-10,?_⟩
    rw [mul_comm (M*q-100*shift q),(Triple.two_last_iff hm hr hq hrq hb).mp ha,
      Triple.target]
    ring
  have hq' : 10 < q := by
    have := Nat.le_mul_of_pos_right M (hu.trans_le hu')
    have := Nat.le_self_pow (by decide : 2 ≠ 0) (M*L)
    have := shift_le hr.pos
    omega
  have ht := (Nat.digits_length_le_iff (b:=10) (by decide) r).mpr (hrq.trans (lt_shift q))
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le ht
  have hs : shift q=10^i*shift r := by unfold shift; rw [hi,add_comm,pow_add]
  obtain ⟨U,hU,hz⟩ := last_remainder (by omega) lo hg hr.pos hrq hd hs h hu hu' hb' hbig
  exact no_last_value (by omega) hg hU (offset_unit hq hq' hc h) hz

theorem last_leading (hm : 2 ≤ M) (hr : r.Prime) (hq : q.Prime) (hrq : r < q)
    (hb : ∀ p ∈ M.primeFactors, p < r) (ha : a (M*r*q)=M*r*q)
    (hf : 0<f) (hw : 0<W) (hW : W<10^f) (hs : S<10^l)
    (he : q=copies 0 W f t*10^l+S) (hlen : (Nat.digits 10 q).length=f*t+l) :
    (Nat.digits 10 r).length ≤ 2*((Nat.digits 10 M).length+f+l)+1 := by
  have hc : (10^f-1).Coprime 10 := by
    apply Nat.coprime_of_dvd'
    intro d _ hx hy
    have hd := hy.trans (Nat.pow_dvd_pow 10 (show 1≤f from hf))
    exact (Nat.dvd_add_right hx).mp (by rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))];exact hd)
  have hd := LowLast.decimal (f:=f) 0 W t l S
  rw [← he,zero_mul,zero_add,← hlen,← shift] at hd
  let b : ℤ := (((10^f-1)*S:ℕ):ℤ)-((W*10^l:ℕ):ℤ)
  have hz : ((10^f-1:ℕ):ℤ)*q=(W:ℤ)*shift q+b := by
    apply_fun (Nat.cast : ℕ → ℤ) at hd
    simp only [Int.natCast_mul,Int.natCast_add] at hd
    unfold b
    simp only [Int.natCast_mul]
    omega
  have hb' : b.natAbs ≤ 10^(f+l) := by
    rw [pow_add]
    have := Nat.mul_le_mul (Nat.sub_le (10^f) 1) hs.le
    have := Nat.mul_le_mul_right (10^l) hW.le
    unfold b
    omega
  have hu' : W ≤ 10^(f+l) := hW.le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have h := last_unit hm hr hq hrq hb ha hc hz hw hu' hb'
  have hm' : 0<M := by omega
  have hm'' := shift_pos M
  have hl : shift r < 10^2*(shift M*10^(f+l))^2 :=
    h.trans_lt (Nat.mul_lt_mul_of_lt_of_le (by decide)
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (lt_shift _).le) _) (by positivity))
  unfold shift at hl
  rw [← pow_add,← pow_mul,← pow_add] at hl
  by_contra! hbad
  exact hl.not_ge (Nat.pow_le_pow_right (by decide) (by omega))

end DecimalFixedPoint.Affine
