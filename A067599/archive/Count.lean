import Multiple
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Prod

/-!
# An unconditional upper bound for all decimal fixed points

Writing the prefix product as u v² and setting 10^i ≤ u < 10^(i+1),
10^j ≤ v < 10^(j+1), we have i + 2j < w ≤ 2D - i.
The width w is recovered from i, j, the decimal length of z, and one bit.
Packing u, v and z in a single natural number gives a bound of order
10^D times a polynomial of degree four in D, for n below 10^(2D).
-/

namespace DecimalFixedPoint.Counting

open OeisA67599

variable {D n i j h u v z w : ℕ}

private theorem exponents {d : ℕ} (c : Crossing D n) (hc : c.u*10^c.w ≤ 10^(2*d)) :
    ∃ i j h t : ℕ, i+j+h ≤ d ∧ t < 2 ∧ i+2*j+2*h-t = c.w ∧
      c.u < 10^(i+1) ∧ c.v < 10^(j+1) ∧ 10^c.w ≤ c.M*(10^h)^2 := by
  let i := Nat.log 10 c.u
  let j := Nat.log 10 c.v
  have hi : 10^i ≤ c.u := Nat.pow_log_le_self 10 c.posU.ne'
  have hj : 10^j ≤ c.v := Nat.pow_log_le_self 10 c.posV.ne'
  have hm : 10^(i+2*j) ≤ c.M := by
    rw [pow_add, mul_comm 2 j, pow_mul, c.prod]
    exact Nat.mul_le_mul hi (Nat.pow_le_pow_left hj _)
  have h₁ : i+2*j < c.w := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp
    (hm.trans_lt c.before)
  have h₂ : i+c.w ≤ 2*d := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 10)).mp
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ hi).trans hc
  let h := (c.w-i-2*j+1)/2
  have ht : c.w ≤ i+2*j+2*h ∧ i+2*j+2*h ≤ c.w+1 := by unfold h;omega
  have hb : i+j+h ≤ d := by omega
  refine ⟨i,j,h,i+2*j+2*h-c.w,hb,by omega,by omega,
    Nat.lt_pow_succ_log_self (by decide : 1 < 10) _,
    Nat.lt_pow_succ_log_self (by decide : 1 < 10) _,?_⟩
  apply (Nat.pow_le_pow_right (by decide : 0 < 10) ht.1).trans
  rw [pow_add, mul_comm 2 h, pow_mul]
  exact Nat.mul_le_mul_right _ hm

private theorem packed_lt {a x b y : ℕ} (hx : x < a) (hy : y < b) : x + a*y < a*b := by
  have hh := Nat.mul_le_mul_left a hy
  rw [Nat.mul_succ] at hh
  omega

private theorem pack (hi : u < 10^(i+1)) (hj : v < 10^(j+1))
    (hz : z < 6*10^h) (hd : i+j+h ≤ D) :
    u + 10^(i+1)*(v + 10^(j+1)*z) < 600*10^D := by
  apply (packed_lt hi (packed_lt hj hz)).trans_le
  calc
    _ = 600*10^(i+j+h) := by rw [pow_add,pow_add,pow_add,pow_add];ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hd)

private theorem unpack {a x y : ℕ} (hx : x < a) :
    (x+a*y) % a = x ∧ (x+a*y)/a = y := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
    Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hx), Nat.div_eq_of_lt hx, zero_add]
  exact ⟨rfl,rfl⟩

/-- Finite box of encodings. -/
abbrev SizedTags (D d : ℕ) := Fin (d+1) × Fin (d+1) × Fin 2 × Fin (2*D+1) ×
    Fin (16*D+1) × Fin (600*10^d)

abbrev Tags (D : ℕ) := SizedTags D D

noncomputable def decodeAux (i j t b k x : ℕ) : ℕ :=
  let u := x % 10^(i+1)
  let y := x / 10^(i+1)
  let v := y % 10^(j+1)
  let z := y / 10^(j+1)
  let h := Nat.log 10 z
  let w := i + 2*j + 2*h - t
  readBlock (u*v^2) b (10^(w-b)) (10^h) z k

noncomputable def decodeSized {d : ℕ} (tag : SizedTags D d) : ℕ :=
  let (i,j,t,b,k,x) := tag
  decodeAux i j t b k x

noncomputable def decode (tag : Tags D) : ℕ := decodeSized tag

private theorem recover {t b k : ℕ} (hi : u < 10^(i+1)) (hj : v < 10^(j+1))
    (hz : 10^h ≤ z) (hz' : z < 6*10^h) (hw : i+2*j+2*h-t = w) :
    decodeAux i j t b k (u + 10^(i+1)*(v + 10^(j+1)*z)) =
      readBlock (u*v^2) b (10^(w-b)) (10^h) z k := by
  have hh : Nat.log 10 z = h := Nat.log_eq_of_pow_le_of_lt_pow hz
    (by rw [pow_succ];omega)
  obtain ⟨hu₁,hu₂⟩ := unpack (y := v + 10^(j+1)*z) hi
  obtain ⟨hv₁,hv₂⟩ := unpack (y := z) hj
  simp only [decodeAux, hu₁,hu₂,hv₁,hv₂,hh,hw]

/-- A smaller capacity reduces the size of the packed coordinate. -/
theorem encodable_at {d : ℕ} (hn : 2 ≤ n) (hD : n < 10^(2*D)) (c : Crossing D n)
    (hc : c.u * 10^c.w ≤ 10^(2*d)) :
    ∃ tag : SizedTags D d, decodeSized tag = n := by
  obtain ⟨i,j,h,t,hd,ht,hw,hi,hj,hk⟩ := exponents c hc
  obtain ⟨z,k,hz,hz',he,hr⟩ := c.record hn hD hk
  refine ⟨(⟨i,by omega⟩,⟨j,by omega⟩,⟨t,ht⟩,⟨c.b,Nat.lt_succ_of_le (c.digits.trans c.width_le)⟩,
    ⟨k,he⟩,⟨_,pack hi hj hz' hd⟩),?_⟩
  change decodeAux i j t c.b k (c.u+10^(i+1)*(c.v+10^(j+1)*z)) = n
  rw [recover hi hj hz hz' hw, ← c.prod]
  exact hr

/-- Every solution is in the image of the decoder. -/
theorem encodable (hn : 2 ≤ n) (ha : a n = n) (hD : n < 10^(2*D)) :
    ∃ tag : Tags D, decode tag = n := by
  obtain ⟨c⟩ := crossing_exists hn ha hD
  exact encodable_at hn hD c c.capacity

end DecimalFixedPoint.Counting

namespace DecimalFixedPoint

open OeisA67599 Counting

/-- Number of solutions of the original problem in [2,X). -/
def fixedCount (X : ℕ) : ℕ :=
  ((Finset.range X).filter (fun n => 2 ≤ n ∧ a n = n)).card

/-- Unconditional, with no restriction on the multiplicities, number of
primes or position of a prime with multiplicity one. -/
theorem fixedCount_le {X D : ℕ} (hX : X ≤ 10^(2*D)) :
    fixedCount X ≤ 600*10^D*(D+1)^2*2*(2*D+1)*(16*D+1) := by
  have h : (Finset.range X).filter (fun n => 2 ≤ n ∧ a n = n) ⊆
      (Finset.univ : Finset (Tags D)).image decode := by
    intro n hn
    obtain ⟨hn,hn',ha⟩ := Finset.mem_filter.mp hn
    obtain ⟨tag,ht⟩ := encodable hn' ha ((Finset.mem_range.mp hn).trans_le hX)
    exact Finset.mem_image.mpr ⟨tag, Finset.mem_univ _, ht⟩
  apply ((Finset.card_le_card h).trans Finset.card_image_le).trans_eq
  rw [Finset.card_univ]
  simp only [Tags,SizedTags,Fintype.card_prod,Fintype.card_fin]
  ring

end DecimalFixedPoint
