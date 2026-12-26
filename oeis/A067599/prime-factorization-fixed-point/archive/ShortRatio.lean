import PeriodStrict

/-! # Possible decimal ratios when the spacing is at most one digit longer -/

namespace DecimalFixedPoint.ShortPeriod

open OeisA67599 Progression

variable {m d h V w k j t : ℕ}

/-- Entries are the multiplier of m−10, the leading numerator and the trailing offset. -/
def rows : List (ℕ × ℕ × ℕ) :=
  [(19,1,2),(29,1,3),(39,1,4),(49,1,5),(59,1,6),(69,1,7),(79,1,8),(89,1,9),
    (99,1,10),(91,9,1),(93,7,1),(97,3,1),(99,1,1)]

structure Data (m h V w k t : ℕ) : Prop where
  hm : 2 ≤ m
  hh : 0<h
  hb : 10*a m < m-10
  hV : (m-10)*V+1=10^h
  row : (V,w,k) ∈ rows
  ha : V*a m+k=w*10^t
  top : m≤100*a m+11

theorem entry (hrow : (V,w,k) ∈ rows) :
    10*w<V ∧ V<100 ∧ 0<w ∧ 0<k ∧ k<V ∧ Nat.Coprime 10 V := by
  have h : ∀ v ∈ rows, 10*v.2.1<v.1 ∧ v.1<100 ∧ 0<v.2.1 ∧ 0<v.2.2 ∧
      v.2.2<v.1 ∧ Nat.Coprime 10 v.1 := by decide +kernel
  exact h _ hrow

private theorem listed (hv : V<100) (h₀ : V≠9) (hc : ¬2 ∣ V) (hc' : ¬5 ∣ V)
    (hj : 0<j) (hw : 0<w) (hw' : 10*w≤10^j) (he : k*10^j=V+w)
    (hk : 0<k) : (V,w,k) ∈ rows := by
  have h₁ := Nat.le_mul_of_pos_left (10^j) hk
  have h₂ : j≤2 := by
    by_contra! hj'
    have := Nat.pow_le_pow_right (by decide : 0<10) (show 3≤j by omega)
    omega
  interval_cases j
  · norm_num at hw' he
    have hw₁ : w=1 := by omega
    have hk₁ : 2≤k := by omega
    have hk₂ : k≤10 := by omega
    have hv₁ : V=10*k-1 := by omega
    rw [hw₁,hv₁]
    interval_cases k <;> decide
  norm_num at hw' he
  have hk₁ : k=1 := by omega
  have hw₁ : w=100-V := by omega
  have hv₁ : 90≤V := by omega
  rw [hk₁,hw₁]
  interval_cases V <;> first | decide | omega

theorem make (hd : fits m d) (hb : 10*a m < m-10)
    (hh : 0<h) (hV : (m-10)*V+1=10^h) (hv : V<100) :
    ∃ w k t, Data m h V w k t := by
  have hm : 2 ≤ m := by omega
  have hA := Balance.code_lower hm
  have h₀ : V≠9 := by
    intro hz
    rw [hz,mul_comm] at hV
    apply no_repdigit hd hb hh (show 1≤9 by decide)
    rw [one_mul]
    have := Tiles.nines h
    omega
  have hc : ¬2 ∣ V ∧ ¬5 ∣ V := by
    have hw : 10 ∣ 10^h := Nat.pow_dvd_pow 10 hh
    rw [← hV] at hw
    constructor <;> intro hx <;> have := dvd_mul_of_dvd_right hx (m-10) <;> omega
  obtain ⟨j,k,hj,hj',hk,hk',_,he,_⟩ := period_cut hd hb hh
    (one_mul (m-10)).symm hV
  have ht : 10^h=10^j*10^(h-j) := by rw [← pow_add,Nat.add_sub_of_le hj']
  rw [ht,← mul_assoc k] at he
  have he' : V<k*10^j := by
    by_contra! hn
    have := Nat.mul_le_mul_right (10^(h-j)) hn
    omega
  let w := k*10^j-V
  have hw : 0<w := Nat.sub_pos_of_lt he'
  have hw₀ : k*10^j=V+w := (Nat.add_sub_of_le he'.le).symm
  rw [hw₀,add_mul] at he
  have ha : V*a m+k=w*10^(h-j) := by omega
  have hw' : 10*w≤10^j := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<10^(h-j))
    rw [mul_assoc,← ha,← ht,← hV]
    have hz := Nat.mul_le_mul_right V hb
    rw [Nat.succ_mul,mul_assoc,mul_comm (a m)] at hz
    omega
  have hr := listed hv h₀ hc.1 hc.2 hj hw hw' hw₀ hk
  refine ⟨w,k,h-j,hm,hh,hb,hV,hr,ha,?_⟩
  have h₂ : 10^j≤100 := by
    have hl := Nat.le_mul_of_pos_left (10^j) hk
    by_contra! hbad
    have hz := (Nat.pow_lt_pow_iff_right (by decide : 1<10)).mp (show 10^2<10^j from hbad)
    have := Nat.pow_le_pow_right (by decide : 0<10) (show 3≤j from hz)
    omega
  have h₃ := Nat.mul_le_mul_right (10^(h-j)) h₂
  have h₄ := Nat.le_mul_of_pos_left (10^(h-j)) hw
  rw [← ht] at h₃
  have h₅ : (V=99 ∧ k=1) ∨ 10^j=10 ∨ (2≤w ∧ k=1) := by
    by_cases hz : j=1
    · right;left;rw [hz,pow_one]
    have := Nat.pow_le_pow_right (by decide : 0<10) (show 2≤j by omega)
    rw [show 10^j=100 by omega] at hw₀
    omega
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<V)
  rw [add_mul,mul_assoc,mul_comm (a m)]
  have hm' : m*V=(m-10)*V+10*V := by rw [← add_mul,Nat.sub_add_cancel (by omega)]
  rcases h₅ with ht'|ht'|ht'
  · omega
  · rw [ht'] at ht
    omega
  · have := Nat.mul_le_mul_right (10^(h-j)) ht'.1
    omega

end DecimalFixedPoint.ShortPeriod
