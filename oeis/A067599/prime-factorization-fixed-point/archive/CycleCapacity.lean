import CycleFront

/-! # Distinct primes of multiplicity one need distinct positions or distinct lengths -/

namespace DecimalFixedPoint.Triples
open OeisA67599 Tiles Progression

variable {n W b p q x z P S c V : ℕ}

/-- The different rotations ending in 1. -/
def ends (W : ℕ) := ({W,left W,right W} : Finset ℕ).filter (fun c => c%10=1)

private theorem read_at (h : Pattern n W b) (hz : 0<z) (hS : S<10^x)
    (hA : a n=(P*shift z+z)*10^x+S) :
    ∃ c ∈ ({W,left W,right W} : Finset ℕ), shift z ∣ 999*z+c := by
  rw [h.ha] at hA
  have hs : z*10^x ≤ n :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left z (P*shift z))).trans (by omega)
  have hi : shift z*10^x ∣ 10^(3*b) := by
    have ht := (Nat.mul_le_mul_right (10^x) (shift_le hz)).trans_lt
      (by rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left (hs.trans_lt h.size.1) (by decide))
    rw [shift,← pow_add,mul_comm 10 (10^(3*b)),← pow_succ] at ht
    rw [shift,← pow_add]
    exact pow_dvd_pow _ (Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<10)).mp ht))
  have hw := h.hw
  have hw' := h.hw'
  obtain ⟨a,c,_,hc,_,hcx,he⟩ := extract (E:=0) hA hS (by omega : 0<W)
    (by simpa using hi.trans h.size.2)
  have hc' : c≤999 := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<10^x)
    omega
  have hx : c*10^x ≡ W [MOD 999] := by
    rw [hcx]
    exact Nat.ModEq.modulus_mul_add
  refine ⟨c,?_,⟨a,by rw [mul_comm _ a];omega⟩⟩
  simpa only [Finset.mem_insert,Finset.mem_singleton] using turns h.hw h.hw' hc hc' hx

def singles (n : ℕ) := n.primeFactors.filter (fun p => n.factorization p=1)

private theorem singleton_end (h : Pattern n W b) (hp : p ∈ singles n) :
    ∃ c ∈ ends W, shift (10*p+1) ∣ 999*(10*p+1)+c := by
  obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
  obtain ⟨M,x,S,hS,hA⟩ := pair_position h.hn hp he
  obtain ⟨c,hc,hd⟩ := read_at h (by omega) hS hA
  have ht : 10 ∣ shift (10*p+1) := by
    have hl := (Nat.lt_digits_length_iff (b:=10) (k:=0) (by decide) (10*p+1)).mpr
      (by simp)
    rw [shift]
    simpa only [pow_one] using pow_dvd_pow 10 hl
  have := ht.trans hd
  exact ⟨c,Finset.mem_filter.mpr ⟨hc,by omega⟩,hd⟩

theorem same_digits (hv : Nat.Coprime 10 V)
    (hi : (Nat.digits 10 p).length=(Nat.digits 10 q).length)
    (hp : shift p ∣ V*p+c) (hq : shift q ∣ V*q+c) : p=q := by
  have he : shift p=shift q := by rw [shift,shift,hi]
  rw [he] at hp
  have h := (Nat.modEq_zero_iff_dvd.mpr hp).trans (Nat.modEq_zero_iff_dvd.mpr hq).symm
  have hg : (shift q).Coprime V := hv.pow_left _
  have ht := Nat.ModEq.cancel_left_of_coprime hg.gcd_eq_one (Nat.ModEq.add_right_cancel' c h)
  exact ht.eq_of_lt_of_lt (he ▸ lt_shift p) (lt_shift q)

theorem Pattern.capacity (h : Pattern n W b)
    (hmax : ∀ p ∈ n.primeFactors, p≤q) :
    (singles n).card ≤ ((Nat.digits 10 q).length-2)*(ends W).card := by
  let i := (Nat.digits 10 q).length
  have hc (p : ℕ) (hp : p ∈ singles n) := singleton_end h hp
  choose! C hC hd using hc
  let g := fun p => ((Nat.digits 10 (10*p+1)).length,C p)
  have hm : Set.MapsTo g ↑(singles n) ↑(Finset.Icc 4 (i+1) ×ˢ ends W) := by
    intro p hp
    have hh := (Finset.mem_filter.mp hp).1
    have h₀ := h.hw.trans (h.leading.2.1 p hh)
    have h₁ := (hmax _ hh).trans_lt (lt_shift q)
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,hC p hp⟩
    · exact (Nat.lt_digits_length_iff (b:=10) (k:=3) (by decide) (10*p+1)).mpr (by omega)
    apply (Nat.digits_length_le_iff (b:=10) (by decide) _).mpr
    rw [pow_succ,show 10^i=shift q by rfl]
    omega
  have hg : Set.InjOn g ↑(singles n) := by
    intro p hp r hr he
    obtain ⟨hi,hc⟩ := Prod.mk.inj he
    have hd₀ := hd p hp
    rw [hc] at hd₀
    have := same_digits (by decide : Nat.Coprime 10 999) hi hd₀ (hd r hr)
    omega
  have hu := Finset.card_le_card_of_injOn g hm hg
  rw [Finset.card_product,Nat.card_Icc,show i+1+1-4=i-2 by omega] at hu
  exact hu

end DecimalFixedPoint.Triples
