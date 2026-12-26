import TinyScan
import TinyValid

/-! # All possible lengths, including imprimitive quotients -/

namespace DecimalFixedPoint.Tiny

open OeisA67599 Progression Tri

variable {m d : ℕ}

private theorem covered_small (hm : 2 ≤ m) (hl : 10*a m < m-10)
    (hd : fits m d) (hb : m-10 < 10^6) : test m (10*a m) = true := by
  rcases cases hm hl hd hb with ⟨p,u,hp,hp₁,hp₂,hp₅,hu,hu',he,ha⟩ |
    ⟨p,u,r,v,hp,hu,hu',hr,hpr,hr₁,hr₂,hv,hv',he,ha⟩
  · have ht := List.all_eq_true.mp single_checked p (List.mem_range.mpr (by omega))
    have hn : Nat.beq p 5 = false := by
      cases h : Nat.beq p 5
      · rfl
      · exact (hp₅ (Nat.beq_eq.mp h)).elim
    rw [Nat.ble_eq.mpr hp₁,hn,primeTest_iff.mpr ⟨hp,by omega⟩] at ht
    rw [ha,he]
    have hy := List.all_eq_true.mp ht u (List.mem_range.mpr (by omega))
    rw [Nat.ble_eq.mpr hu] at hy
    exact hy
  have ht := List.all_eq_true.mp double_checked p (by simpa using hp)
  have hs := List.all_eq_true.mp ht r (List.mem_range.mpr hr₂)
  rw [Nat.ble_eq.mpr (show p+1 ≤ r from hpr),Nat.ble_eq.mpr hr₁,
    primeTest_iff.mpr ⟨hr,by omega⟩] at hs
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
  have hi := List.all_eq_true.mp hs i (List.mem_range.mpr (by omega))
  rw [ha,he]
  exact List.all_eq_true.mp hi j (List.mem_range.mpr (by omega))

theorem lookup (hm : 2 ≤ m) (hl : 10*a m < m-10) (hu : m-10 ≤ 100*a m)
    (hd : fits m d) (hb : m-10 < 10^6) : ∃ x ∈ rows, x.m = m := by
  have ht := covered_small hm hl hd hb
  have h₁ : Nat.ble (10*a m+11) m = true := Nat.ble_eq.mpr (by omega)
  have h₂ : Nat.ble m (10*(10*a m)+10) = true := Nat.ble_eq.mpr (by omega)
  have h₃ : Nat.ble m 1000009 = true := Nat.ble_eq.mpr (by omega)
  generalize he : 10*a m = c at ht h₁ h₂
  rw [test,h₁,h₂,h₃] at ht
  obtain ⟨t,g,hg⟩ : ∃ t g, certificate m = (t,g) := ⟨_,_,rfl⟩
  rw [hg] at ht
  simp only [Bool.and_self,cond_true] at ht
  cases ho : Nat.beq g 0 <;> rw [ho] at ht
  · rw [fits,he] at hd
    exact (reject_sound ht (by omega) hd).elim
  · obtain ⟨x,hx,hb'⟩ := List.any_eq_true.mp ht
    rw [Bool.and_eq_true] at hb'
    exact ⟨x,hx,Nat.beq_eq.mp hb'.1⟩

theorem complete (d m : ℕ) :
    (2 ≤ m ∧ m-10 < 10^6 ∧ 10*a m < m-10 ∧ m-10 ≤ 100*a m ∧ fits m d) ↔
      ∃ x ∈ rows, x.m = m ∧ x.d ≡ d [MOD x.h] := by
  constructor
  · rintro ⟨hm,hb,hl,hu,hd⟩
    obtain ⟨x,hx,rfl⟩ := lookup hm hl hu hd hb
    obtain ⟨_,_,_,_,_,_,_,_,hs⟩ := exact_row hx
    exact ⟨x,hx,rfl,(hs d).mp hd⟩
  rintro ⟨x,hx,rfl,hd⟩
  obtain ⟨hm,hb,ha,hl,hu,_,_,_,hs⟩ := exact_row hx
  rw [ha]
  exact ⟨hm,hb,hl,hu,(hs d).mpr hd⟩

end DecimalFixedPoint.Tiny

