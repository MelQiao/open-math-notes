import Approx
import Crossing

/-!
# Recovering the fixed point after a crossing

For small p retain p and e. For large p retain the displacement of a
multiple of p from a fixed centre, and the index of p in its factorization.
The latter case needs no record of e.
-/

namespace DecimalFixedPoint.Counting

open OeisA67599

variable {M P F K b w D n : ℕ}

/-- A multiple of m in a half-open interval of length at most m is
determined by the right endpoint. -/
theorem recover_small {m x R : ℕ} (hd : m ∣ n)
    (hR : R ≤ m) (h₁ : x*R ≤ n) (h₂ : n < (x+1)*R) :
    ((x+1)*R-1)/m*m = n := by
  obtain ⟨y,rfl⟩ := hd
  rw [Nat.succ_mul] at h₂ ⊢
  rw [mul_comm m y] at h₁ h₂ ⊢
  rw [Nat.div_eq_of_lt_le (k := y) (by omega) (by rw [Nat.succ_mul];omega)]

private theorem length_le {l : List ℕ} (hp : ∀ p ∈ l, Nat.Prime p) :
    2^l.length ≤ l.prod := by
  induction l with
  | nil => exact le_rfl
  | cons p l ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (hp p (List.mem_cons_self ..)).two_le
      (ih fun q hq => hp q (List.mem_cons_of_mem p hq))

theorem bit_bound (D : ℕ) : 10^(2*D) ≤ 2^(8*D) := by
  rw [pow_mul,pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

private theorem locate_factor {p L v : ℕ} (hp : p.Prime) (hL : 0 < L) (hd : p ∣ L)
    (hn : n < 10^(2*D)) (hv : v ≤ 2*10^(2*D)) (hl : L ≤ v*n) :
    ∃ i : ℕ, i < 16*D+1 ∧ L.primeFactorsList[i]? = some p := by
  have hmem := (Nat.mem_primeFactorsList hL.ne').mpr ⟨hp,hd⟩
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hmem
  obtain ⟨hi',_⟩ := List.getElem?_eq_some_iff.mp hi
  have h₁ := length_le (l := L.primeFactorsList) (fun _ h => Nat.prime_of_mem_primeFactorsList h)
  rw [Nat.prod_primeFactorsList hL.ne'] at h₁
  have h₂ : L < 2^(16*D+1) := by
    have hx := bit_bound D
    calc
      L ≤ 2*2^(8*D) * n := hl.trans (Nat.mul_le_mul_right _ (hv.trans (Nat.mul_le_mul_left 2 hx)))
      _ < 2*2^(8*D) * 2^(8*D) := Nat.mul_lt_mul_of_pos_left (hn.trans_le hx) (by positivity)
      _ = _ := by rw [mul_assoc, ← pow_add, pow_succ', show 8*D + 8*D = 16*D by omega]
  exact ⟨i,hi'.trans ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (h₁.trans_lt h₂)),hi⟩

/-- Use the same approximation for all fixed points with these parameters. -/
noncomputable def readLarge (M P F K z i : ℕ) : ℕ :=
  let h := approx M F (2*(P/K))
  let L := z + centre M (a M) P F h.1 - 2*K
  let p := L.primeFactorsList[i]?.getD 0
  M * (L + h.2 * p) / h.1

/-- Given M, b, F and K, the two remaining numbers are z in [K,6K)
and i in [0,16D+1). -/
noncomputable def readBlock (M b F K z i : ℕ) : ℕ :=
  if 10^b ≤ K then
    let p := z-K
    let R := F / shift i
    ((partialCode M b p i + 1)*R-1) / (M*p^i) * (M*p^i)
  else
    readLarge M (10^b) F K z i

namespace Crossing

variable (c : Crossing D n)

theorem pos : 0 < c.M := c.prod.symm ▸ Nat.mul_pos c.posU (Nat.pow_pos c.posV)

theorem width_le : c.w ≤ 2*D :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 10)).mp
    ((Nat.le_mul_of_pos_left _ c.posU).trans c.capacity)

theorem total : 10^c.b * 10^(c.w-c.b) = 10^c.w := by
  rw [← pow_add, Nat.add_sub_of_le c.digits]

private theorem bounds :
    (a c.M*10^c.b + c.p)*10^(c.w-c.b) < n ∧
    n < (a c.M*10^c.b + c.p + 1)*10^(c.w-c.b) := by
  have hr : 0 < c.R := Nat.pos_of_mul_pos_left
    ((by positivity : 0 < 10^(c.w-c.b)).trans_eq c.remaining)
  rw [c.remaining, ← mul_assoc, ← mul_assoc]
  constructor
  · refine lt_of_lt_of_le ?_ c.lower
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right c.exp) hr
  · refine c.upper.trans_le (Nat.mul_le_mul_right _ ?_)
    rw [Nat.succ_mul, partialCode, add_assoc]
    exact Nat.add_le_add_left (lt_shift c.e) _

private theorem small_record (hn : 2 ≤ n) (hD : n < 10^(2*D)) (hp : 10^c.b ≤ K) :
    ∃ z i : ℕ, K ≤ z ∧ z < 6*K ∧ i < 16*D+1 ∧
    readBlock c.M c.b (10^(c.w-c.b)) K z i = n := by
  have h₁ := c.maxP.trans_le hp
  have h₂ : 2^c.e < 2^(8*D) := by
    have he := Nat.pow_le_pow_left c.prime.two_le c.e
    exact ((he.trans (Nat.le_mul_of_pos_left _ c.pos)).trans
      (Nat.le_of_dvd (by omega) c.div)).trans_lt (hD.trans_le (bit_bound D))
  have he := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h₂
  refine ⟨K+c.p,c.e,by omega,by omega,by omega,?_⟩
  simp only [readBlock,if_pos hp,Nat.add_sub_cancel_left,c.remaining,
    Nat.mul_div_cancel_left _ (shift_pos c.e)]
  exact recover_small c.div c.after c.lower c.upper

private theorem large_record (hD : n < 10^(2*D)) (hK : 0 < K)
    (hw : 10^c.w ≤ c.M*K^2) (hP : K < 10^c.b) (hdiv : K ∣ 10^c.b) :
    ∃ z i : ℕ, K ≤ z ∧ z < 6*K ∧ i < 16*D+1 ∧
    readBlock c.M c.b (10^(c.w-c.b)) K z i = n := by
  let P := 10^c.b
  let F := 10^(c.w-c.b)
  let T := P/K
  have ht : 0 < T := Nat.div_pos hP.le hK
  have he : P = K*T := (Nat.mul_div_cancel' hdiv).symm
  let g := approx c.M F (2*T)
  have hg : Near c.M F (2*T) g.1 g.2 := approx_spec c.pos _ (by omega)
  obtain ⟨y, hy⟩ : c.M*c.p ∣ n := dvd_trans (Nat.mul_dvd_mul_left _
    (dvd_pow_self c.p c.exp.ne')) c.div
  obtain ⟨L,hL,hd,hval,h₁,h₂⟩ := encode_multiple c.pos hK ht he
    (c.total.trans_le hw) c.prime.pos c.maxP hg c.prefix_pos hy c.bounds.1 c.bounds.2
  have hv : g.1 ≤ 2*10^(2*D) := hg.le.trans (Nat.mul_le_mul_left _
    ((Nat.div_le_self P K).trans (Nat.pow_le_pow_right (by decide) (c.digits.trans c.width_le))))
  have hle : L ≤ g.1*n := (Nat.le_add_right _ _).trans
    ((Nat.le_mul_of_pos_left _ c.pos).trans_eq hval)
  obtain ⟨i,hi,hi'⟩ := locate_factor c.prime hL hd hD hv hle
  let J := centre c.M (a c.M) P F g.1
  let z := 2*K + L - J
  change J ≤ L+K at h₁
  change L ≤ J+3*K at h₂
  have hz : z+J-2*K = L := by unfold z;omega
  refine ⟨z,i,by unfold z;omega,by unfold z;omega,hi,?_⟩
  rw [readBlock,if_neg hP.not_ge]
  change c.M*((z+J-2*K)+g.2*(((z+J-2*K).primeFactorsList[i]?).getD 0)) / g.1 = n
  rw [hz,hi']
  exact (congrArg (· / g.1) hval).trans (Nat.mul_div_cancel_left _ hg.pos)

theorem record (hn : 2 ≤ n) (hD : n < 10^(2*D)) {h : ℕ}
    (hw : 10^c.w ≤ c.M*(10^h)^2) :
    ∃ z i : ℕ, 10^h ≤ z ∧ z < 6*10^h ∧ i < 16*D+1 ∧
    readBlock c.M c.b (10^(c.w-c.b)) (10^h) z i = n := by
  rcases le_or_gt (10^c.b) (10^h) with hp | hp
  · exact c.small_record hn hD hp
  · exact c.large_record hD (by positivity) hw hp (pow_dvd_pow _ (le_of_lt
      ((Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp hp)))

end Crossing

end DecimalFixedPoint.Counting
