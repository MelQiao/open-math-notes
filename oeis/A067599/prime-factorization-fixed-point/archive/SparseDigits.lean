import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two nonzero digits in small multiples of powers of 37 and 74 -/

namespace DecimalFixedPoint.SparseDigits

variable {A a b c n w z : ℕ}

def allowed (A c : ℕ) : Prop :=
  (A=37 ∧ (c=1 ∨ c=2)) ∨ (A=74 ∧ (c=1 ∨ c=5))

private theorem periodic {v s t i : ℕ} (hs : 2 ≤ s) (hst : s < t) (hi : 2 ≤ i)
    (he : v^s ≡ v^t [MOD 93240]) :
    ∃ j, 2 ≤ j ∧ j < t ∧ v^i ≡ v^j [MOD 93240] := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases ht : i < t
    · exact ⟨i,hi,ht,Nat.ModEq.refl _⟩
    obtain ⟨j,hj,hjt,hm⟩ := ih (s+(i-t)) (by omega) (by omega)
    refine ⟨j,hj,hjt, Nat.ModEq.trans ?_ hm⟩
    have h := he.symm.mul_right (v^(i-t))
    rwa [← pow_add,← pow_add,Nat.add_sub_of_le (by omega : t ≤ i)] at h

private def spots : List ℕ :=
  [407,703,4070,7030,20350,27047,30007,46990,47323,47360,69967,70004,83990]

set_option maxHeartbeats 1000000 in
private theorem first_table (a b : Fin 10) (z : Fin 2) (w : Fin 9)
    (ha : 0 < a.val) (hb : 0 < b.val) (hw : 2 ≤ w.val)
    (hd : 37 ∣ 10^z.val*(a.val*10^w.val+b.val)) :
    (10^z.val*(a.val*10^w.val+b.val))%93240 ∈ spots := by
  revert a b z w
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem second_table (c : Fin 10) (n : Fin 14) (hn : 2 ≤ n.val) :
    c.val*37^n.val%93240 ∉ spots ∧ c.val*74^n.val%93240 ∉ spots := by
  revert c n
  decide +kernel

private theorem two_long (hA : A=37 ∨ A=74) (ha : 0<a) (ha' : a<10)
    (hb : 0<b) (hb' : b<10) (hc : c<10) (hz : z≤1) (hw : 2≤w) (hn : 2≤n)
    (he : 10^z*(a*10^w+b)=c*A^n) : False := by
  obtain ⟨i,hi,hi',h10⟩ := periodic (v:=10) (s:=3) (t:=9) (by decide) (by decide)
    hw (by decide +kernel)
  obtain ⟨j,hj,hj',hA'⟩ : ∃ j, 2 ≤ j ∧ j < 14 ∧ A^n ≡ A^j [MOD 93240] := by
    rcases hA with rfl|rfl
    · exact periodic (v:=37) (s:=1+1) (t:=14) (by decide) (by decide) hn (by decide +kernel)
    obtain ⟨j,hj,hj',h⟩ := periodic (v:=74) (s:=3) (t:=9) (by decide) (by decide)
      hn (by decide +kernel)
    exact ⟨j,hj,by omega,h⟩
  have hm : 10^z*(a*10^i+b) ≡ c*A^j [MOD 93240] := by
    apply Nat.ModEq.trans (b:=10^z*(a*10^w+b))
    · exact ((h10.symm.mul_left a).add_right b).mul_left _
    rw [he]
    exact hA'.mul_left _
  have hd : 37 ∣ 10^z*(a*10^i+b) := by
    have hd₀ : 37 ∣ c*A^j := dvd_mul_of_dvd_right
      (dvd_pow (by rcases hA with rfl|rfl <;> decide) (by omega : j≠0)) _
    exact (Nat.modEq_zero_iff_dvd.mp ((hm.of_dvd (by decide : 37 ∣ 93240)).trans
      (Nat.modEq_zero_iff_dvd.mpr hd₀)))
  have hout := first_table ⟨a,ha'⟩ ⟨b,hb'⟩ ⟨z,by omega⟩ ⟨i,hi'⟩ ha hb hi hd
  change 10^z*(a*10^i+b)%93240 ∈ spots at hout
  rw [show 10^z*(a*10^i+b)%93240 = c*A^j%93240 from hm] at hout
  obtain ⟨h₁,h₂⟩ := second_table ⟨c,hc⟩ ⟨j,hj'⟩ hj
  rcases hA with rfl|rfl
  · exact h₁ hout
  exact h₂ hout

theorem two_digits (hA : A=37 ∨ A=74) (ha : 0<a) (ha' : a<10)
    (hb : 0<b) (hb' : b<10) (hc : 0<c) (hc' : c<10) (hn : 0<n)
    (he : 10^z*(a*10^w+b)=c*A^n) : n=1 ∧ allowed A c := by
  have hz : z ≤ 1 := by
    by_contra! h
    have hv : 25 ∣ 10^z := dvd_trans (by decide : 25 ∣ 10^2)
      (pow_dvd_pow 10 (by omega : 2≤z))
    have ht := dvd_mul_of_dvd_left hv (a*10^w+b)
    rw [he] at ht
    have hg : Nat.Coprime 25 A := by rcases hA with rfl|rfl <;> decide
    have := (hg.pow_right n).dvd_of_dvd_mul_right ht
    omega
  have hi : n=1 := by
    by_contra! h
    have hw : 2≤w := by
      by_contra! h'
      have h₀ := Nat.pow_le_pow_right (by omega : 0<A) (by omega : 2≤n)
      have h₁ := h₀.trans (Nat.le_mul_of_pos_left (A^n) hc)
      interval_cases w <;> interval_cases z <;> norm_num at he <;>
        rcases hA with rfl | rfl <;> norm_num at h₁ <;> omega
    exact two_long hA ha ha' hb hb' hc' hz hw (by omega) he
  rw [hi,pow_one] at he
  have hw : w < 3 := by
    by_contra! h
    have hw₀ := Nat.pow_le_pow_right (by decide : 0<10) (by omega : 3≤w)
    have ht := (Nat.le_mul_of_pos_left (10^w) ha).trans ((Nat.le_add_right _ b).trans
      (Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0<10) z)))
    rcases hA with rfl|rfl <;> omega
  refine ⟨hi,?_⟩
  unfold allowed
  interval_cases w <;> interval_cases z <;> rcases hA with rfl|rfl <;> norm_num at he <;> try omega
  all_goals interval_cases c <;> omega

end DecimalFixedPoint.SparseDigits
