import CycleParse
import BalanceCode

/-! # Search for a small possible period in the prefix equation -/

namespace DecimalFixedPoint.ShortCycle

open OeisA67599 Progression

def matchCode (b : ℕ) : ℕ → Bool
  | 0 => false
  | i+1 =>
    let a := b - (10^i)%b
    (bif Nat.ble (10*a+1) b then
      bif Nat.ble b (100*a) then possible 5 (b+10) a else false
    else false) || matchCode b i

def visit (f : ℕ → Bool) : List ℕ → ℕ → Bool
  | [], x => f x
  | p :: l, x => visit f l x || visit f l (x*p)

variable {b x p i m h d : ℕ}

theorem hit {f : ℕ → Bool} {l : List ℕ} (good : ∀ y ∈ l, Nat.Prime y)
    (hb : b ∣ l.prod) (hf : f (x*b)=true) : visit f l x = true := by
  induction l generalizing b x with
  | nil =>
    simp only [List.prod_nil, Nat.dvd_one] at hb
    rw [hb,mul_one] at hf
    exact hf
  | cons q l ih =>
    rw [visit,Bool.or_eq_true]
    have hl : ∀ y ∈ l, Nat.Prime y := fun y hy => good y (List.mem_cons_of_mem _ hy)
    rw [List.prod_cons] at hb
    have hq := good _ List.mem_cons_self
    by_cases he : q ∣ b
    · obtain ⟨a,rfl⟩ := he
      rw [←mul_assoc] at hf
      exact .inr (ih hl (Nat.dvd_of_mul_dvd_mul_left hq.pos hb) hf)
    exact .inl (ih hl ((hq.coprime_iff_not_dvd.mpr he).symm.dvd_of_dvd_mul_left hb) hf)

theorem found (hi : i<h) (hc : a m = b - (10^i)%b) (hm : m=b+10)
    (hl : 10*a m<b) (hu : b≤100*a m) (hh : m<10^60) : matchCode b h=true := by
  induction h with
  | zero => omega
  | succ h ih =>
    rw [matchCode,Bool.or_eq_true]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with ht|rfl
    · exact .inr (ih ht)
    left
    rw [←hc,←hm]
    simp only [Bool.cond_eq_ite,Nat.ble_eq,if_pos (show 10*a m+1 ≤ b by omega),if_pos hu]
    exact genuine (by omega) hh (by omega) _

theorem match_period (hd : fits m d) (hl : 10*a m < m-10) (hu : m-10≤100*a m)
    (hh : 0<h) (hh' : h<60) (hdv : period m ∣ h) : matchCode (m-10) h=true := by
  let b := m-10
  have hm : 2 ≤ m := by omega
  have ha := Balance.code_lower hm
  obtain ⟨V,hV⟩ := order_iff.mp hdv
  have hv : (m-10)*V+1=10^h := by
    rw [← hV,Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
  obtain ⟨j,k,hj,_,_,_,he,_⟩ :=
    period_cut hd hl hh (show m-10=1*(m-10) by simp) hv
  have h₁ : 0 < 10^h-1 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 10) (show 1≤h from hh)
    omega
  have h₂ := Nat.le_of_dvd h₁ (show m-10 ∣ 10^h-1 from ⟨V,hV⟩)
  have h₃ := Nat.pow_le_pow_right (by decide : 0 < 10) (show h ≤ 59 by omega)
  have h₄ : 10^59+10 < (10:ℕ)^60 := by decide
  apply found (i:=h-j) (by omega) _ (by omega) hl hu (by omega)
  have hz : 10^(h-j) % b < b := Nat.mod_lt _ (by unfold b;omega)
  have hx : b ∣ a m + 10^(h-j)%b := by
    rw [← Nat.modEq_zero_iff_dvd]
    apply Nat.ModEq.trans (Nat.ModEq.add_left _ (Nat.mod_modEq _ _))
    exact Nat.modEq_zero_iff_dvd.mpr (by rw [he];exact dvd_mul_left _ _)
  have he' := Nat.le_of_dvd (by omega : 0 < a m + 10^(h-j)%b) hx
  obtain ⟨u,hu⟩ := hx
  change 10*a m<b at hl
  have ht : u<2 := by
    by_contra! hh
    have := Nat.mul_le_mul_left b hh
    omega
  have : u=1 := by
    by_contra! h
    rw [show u=0 by omega,mul_zero] at hu
    omega
  rw [this,mul_one] at hu
  change a m=b-10^(h-j)%b
  omega

end DecimalFixedPoint.ShortCycle
