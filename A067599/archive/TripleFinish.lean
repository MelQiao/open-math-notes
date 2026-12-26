import TripleTail
import TripleScan
import TriBounds

/-! # Eliminate both positions of a singleton preceding a repeated last prime. -/

namespace DecimalFixedPoint.ThreeEnd
open OeisA67599

private theorem eliminate {X Y K Z : ℕ} (he : X*Y = K*Y+Z) : X-K ∣ Z := by
  refine ⟨Y,?_⟩
  rw [Nat.sub_mul,he,Nat.add_sub_cancel_left]

private theorem pad_eq {e : ℕ} (he : 1 ≤ e) (hl : e < 100) : pad e = shift e :=
  Tri.exp_eq he hl

private theorem scale_five {x : ℕ} (hx : 0 < x) (hx' : x < 100000) :
    shift x ∈ [10,100,1000,10000,100000] := by
  rw [← Tri.scale_eq hx hx',Tri.scale]
  split_ifs <;> simp

private theorem lead_false {p r q v w : ℕ} (hr : 3 ≤ r) (hq : 5 ≤ q)
    (hpr : r < q) (hql : q ≤ 447) (ho : q%2 = 1) (hv : 1 ≤ v) (hv' : v ≤ 14)
    (hw : 3 ≤ w) (hw' : w ≤ 10)
    (hm : p^(1-1)*r^(v-1)*q^(w-1) ≤ 200*shift 1*shift v*shift w)
    (he : code p 1 r v q w = p^1*r^v*q^w) (hc : (branches true).accept = true) : False := by
  have ht : r^(v-1)*q^(w-1) ≤ 2000*pad v*pad w := by
    rw [pad_eq hv (by omega),pad_eq (by omega : 1 ≤ w) (by omega)]
    rw [shift_digit (by decide : 0<1) (by decide),Nat.sub_self,pow_zero,one_mul] at hm
    exact hm
  have hn := excludes hc hr (by omega) hq hpr (by omega) ho hv (by omega)
    (by omega) hw' (.inl ⟨rfl,hw,hv'⟩) (by omega) ht
  simp only [noRoot,if_true,decide_eq_true_eq] at hn
  rw [Tri.scale_eq (by omega : 0 < q) (by omega),Tri.scale_eq (by omega : 0 < r) (by omega),
    pad_eq hv (by omega),pad_eq (by omega : 1 ≤ w) (by omega)] at hn
  rw [code,shift_digit (by decide : 0 < 1) (by decide),pow_one] at he
  apply hn
  apply eliminate (Y := p)
  linear_combination -he

private theorem middle_false {p r q u w : ℕ} (hp : 2 ≤ p) (hpr : p < r) (hrq : r < q)
    (hq : 5 ≤ q) (hpq : p*q ≤ 200000) (ho : q%2 = 1)
    (hu : 2 ≤ u) (hu' : u ≤ 21) (hw : 2 ≤ w) (hw' : w ≤ 10) (h2 : w = 2 → p = 2)
    (hm : p^(u-1)*r^(1-1)*q^(w-1) ≤ 200*shift u*shift 1*shift w)
    (he : code p u r 1 q w = p^u*r^1*q^w) (hc : (branches false).accept = true) : False := by
  have hp' : p ≤ 447 := by
    by_contra! h
    have := Nat.mul_le_mul (show 448 ≤ p by omega) (show 448 ≤ q by omega)
    omega
  have hq' : q < 100000 := by
    have := Nat.mul_le_mul_right q hp
    omega
  have ht : p^(u-1)*q^(w-1) ≤ 2000*pad u*pad w := by
    rw [pad_eq (by omega : 1 ≤ u) (by omega),pad_eq (by omega : 1 ≤ w) (by omega)]
    rw [shift_digit (by decide : 0<1) (by decide),Nat.sub_self,pow_zero,mul_one] at hm
    exact hm.trans (by ring_nf; exact le_rfl)
  have hn := excludes hc hp hp' hq (by omega) hq' ho (by omega) hu' hw hw' (.inr ⟨rfl,hw,hu⟩) h2 ht
  simp only [noRoot,Bool.false_eq_true,if_false,List.all_eq_true] at hn
  have hd := hn (shift r) (scale_five (by omega) (by omega))
  rw [decide_eq_true_eq,Tri.scale_eq (by omega : 0 < q) hq',
    pad_eq (by omega : 1 ≤ u) (by omega),pad_eq (by omega : 1 ≤ w) (by omega)] at hd
  rw [code,shift_digit (by decide : 0 < 1) (by decide),pow_one] at he
  apply hd
  apply eliminate (Y := r)
  linear_combination -he

private theorem once {p r q u v w : ℕ} (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (hs : ∃ z : ℕ, z.Prime ∧ z ∣ p^u*r^v*q^w ∧ ¬ z^2 ∣ p^u*r^v*q^w)
    (hu : 2 ≤ u) (hv : 2 ≤ v) (hw : 2 ≤ w) : False := by
  obtain ⟨z,hz,hd,hn⟩ := hs
  rcases hz.dvd_mul.mp hd with hd | hd
  · rcases hz.dvd_mul.mp hd with hd | hd
    · rw [(Nat.prime_dvd_prime_iff_eq hz hp).mp (hz.dvd_of_dvd_pow hd)] at hn
      exact hn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow p hu) _) _)
    · rw [(Nat.prime_dvd_prime_iff_eq hz hr).mp (hz.dvd_of_dvd_pow hd)] at hn
      exact hn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow r hv) _) _)
  · rw [(Nat.prime_dvd_prime_iff_eq hz hq).mp (hz.dvd_of_dvd_pow hd)] at hn
    exact hn (dvd_mul_of_dvd_right (pow_dvd_pow q hw) _)

theorem last_of_once {p r q u v w : ℕ}
    (h₁ : (branches true).accept = true) (h₂ : (branches false).accept = true)
    (hp : p.Prime) (hr : r.Prime) (hq : q.Prime) (hl : p < r) (ht : r < q)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w)
    (ha : a (p^u*r^v*q^w) = p^u*r^v*q^w)
    (hs : ∃ z : ℕ, z.Prime ∧ z ∣ p^u*r^v*q^w ∧ ¬z^2 ∣ p^u*r^v*q^w) : w = 1 := by
  by_contra! hf
  have hw2 : 2 ≤ w := by omega
  have hp' := hp.two_le
  have hr' : 3 ≤ r := by omega
  have ho := hq.eq_two_or_odd.resolve_left (by omega)
  have hq' : 5 ≤ q := by omega
  rw [equation hp hr hq hl ht hu hv hw] at ha
  have hm := mass hp' hr' hq' hu hv hw ha
  obtain ⟨hu',hv',hw',hql,hpq⟩ := bounds hp' hr' hq' hu hv hw2 hm
  have hsq : w = 2 → p = 2 ∧ 2 ≤ u := by
    rintro rfl
    exact square hp hr hq hl ht hu ha
  rcases hu.eq_or_lt with h | h
  · subst u
    have hw3 : 3 ≤ w := by
      by_contra! h
      have := hsq (by omega)
      omega
    exact lead_false hr' hq' ht (hql hw3) ho hv hv' hw3 hw' hm ha h₁
  rcases hv.eq_or_lt with h' | h'
  · subst v
    exact middle_false hp' hl ht hq' (hpq h) ho h hu' hw2 hw' (fun h => (hsq h).1) hm ha h₂
  exact once hp hr hq hs h h' hw2

end DecimalFixedPoint.ThreeEnd
