import Mass
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A prime-power constraint on the periods in an irredundant cover

Suppose a class with period divisible by p^e has a private point t in
a cover. Write a common period as c·p^v with p ∤ c. Every one of the
points t+c·p^i·a, 0 ≤ i < e and 1 ≤ a < p, needs a different class,
and none belongs to the original class. The classes covering offsets at
level i must themselves have periods divisible by p^(i+1).
-/

namespace DecimalFixedPoint.Span

variable {p e i j a b c v k : ℕ}

/-- Multiples of p in the factorial already supply e copies of p. -/
theorem powers (p e : ℕ) (hp : 0 < p) : p^e ∣ (e*p).factorial := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ',Nat.succ_mul]
    have h : e*p+p = (e*p+p-1)+1 := by omega
    conv_rhs => rw [h,Nat.factorial_succ]
    exact Nat.mul_dvd_mul (by rw [← h];exact dvd_add (dvd_mul_left p e) (dvd_refl _))
      (ih.trans (Nat.factorial_dvd_factorial (by omega)))

/-- A period with cost below K divides the chosen common multiple, prime by prime. -/
theorem prime_mass {K : ℕ} (hp : p.Prime) (ht : e*(p-1) < K) : p^e ∣ mass K := by
  change p^e ∣ (K+K/2).factorial * 2^K
  rcases hp.eq_two_or_odd with he | ho
  · subst p
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) _
  · have hl := hp.two_le
    have hv := Nat.mul_le_mul_left e (show 2 ≤ p-1 by omega)
    have hh : e*p = e*(p-1)+e := by rw [← Nat.mul_succ, show (p-1).succ = p by omega]
    exact dvd_mul_of_dvd_left ((powers p e hp.pos).trans
      (Nat.factorial_dvd_factorial (by omega))) _

/-- Offsets belonging to the first e nonzero p-adic digits. -/
private def gap (c p : ℕ) {e : ℕ} (x : Fin e × Fin (p-1)) :=
  c*p^x.1.val*(x.2.val+1)

private theorem outside {x : Fin e × Fin (p-1)} (hp : p.Prime) (hc : ¬ p ∣ c) :
    ¬p^e ∣ gap c p x := by
  intro hd
  have hi := x.1.isLt
  have ht := (Nat.pow_dvd_pow p (show x.1.val+1 ≤ e from hi)).trans hd
  rw [gap,pow_succ,mul_comm c,mul_assoc] at ht
  have h := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) ht
  rcases hp.dvd_mul.mp h with h | h
  · exact hc h
  · have := Nat.le_of_dvd (Nat.succ_pos _) h
    have := x.2.isLt
    omega

private theorem separate (hp : p.Prime) (hk : k ∣ c*p^v)
    (hi : i ≤ j) (ha : 1 ≤ a) (ha' : a < p) (hb : 1 ≤ b) (hb' : b < p)
    (hne : i = j → a < b)
    (hm : c*p^i*a ≡ c*p^j*b [MOD k]) : k ∣ c*p^i*a := by
  have hh : a < p^(j-i)*b ∧ ¬p ∣ p^(j-i)*b-a := by
    rcases hi.eq_or_lt with he | he
    · rw [← he,Nat.sub_self,pow_zero,one_mul]
      exact ⟨hne he,fun h => by have := Nat.le_of_dvd (by have := hne he;omega) h;omega⟩
    · have hv : p ∣ p^(j-i)*b := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
      have hu : a < p^(j-i)*b := ha'.trans_le
        (Nat.le_of_dvd (Nat.mul_pos (pow_pos hp.pos _) hb) hv)
      exact ⟨hu,fun h => ha'.not_ge (Nat.le_of_dvd ha
        ((Nat.dvd_sub_iff_right hu.le hv).mp h))⟩
  have hz : c*p^j*b = c*p^i*(p^(j-i)*b) := by
    rw [← mul_assoc, mul_assoc c (p^i),← pow_add,Nat.add_sub_of_le hi]
  rw [hz,Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ hh.1.le),← Nat.mul_sub] at hm
  have hv := dvd_mul_of_dvd_left hk (p^i)
  rw [mul_right_comm] at hv
  have hd := Nat.dvd_gcd hm hv
  rw [Nat.gcd_mul_left,((hp.coprime_iff_not_dvd.mpr hh.2).symm.pow_right v).gcd_eq_one,
    mul_one] at hd
  exact dvd_mul_of_dvd_left hd _

/-- A nonempty predicate in the family is a class modulo the given period.
An unused predicate may have period zero. -/
structure Classes (P : ℕ → ℕ → Prop) (period : ℕ → ℕ) : Prop where
  positive : ∀ {f t}, P f t → 0 < period f
  same : ∀ {f t x y}, P f (t+x) → P f (t+y) → x ≡ y [MOD period f]
  back : ∀ {f t d}, period f ∣ d → P f (t+d) → P f t

variable {F : Finset ℕ} {P : ℕ → ℕ → Prop} {period : ℕ → ℕ}
  {K N t f : ℕ}

def Covers (P : ℕ → ℕ → Prop) (F : Finset ℕ) (N : ℕ) :=
  ∀ t, N ≤ t → ∃ f ∈ F, P f t

private theorem forced {x y : Fin e × Fin (p-1)}
    (hp : p.Prime) (hk : k ∣ c*p^v) (hn : x ≠ y)
    (hm : gap c p x ≡ gap c p y [MOD k]) : k ∣ gap c p x ∨ k ∣ gap c p y := by
  have hx := x.2.isLt
  have hy := y.2.isLt
  have ht : x.1.val = y.1.val → x.2.val ≠ y.2.val :=
    fun h h' => hn (Prod.ext (Fin.ext h) (Fin.ext h'))
  by_cases h : x.1.val < y.1.val ∨ (x.1.val = y.1.val ∧ x.2.val < y.2.val)
  · left
    exact separate hp hk (by omega : x.1.val ≤ y.1.val) (Nat.succ_pos _) (by omega)
      (Nat.succ_pos _) (by omega) (by intro;omega) hm
  · right
    exact separate hp hk (by omega : y.1.val ≤ x.1.val) (Nat.succ_pos _) (by omega)
      (Nat.succ_pos _) (by omega) (by intro;omega) hm.symm

private theorem needed (hp : p.Prime) (hk : 0 < k)
    (hd : k ∣ c*p^v) (hn : ¬k ∣ c*p^j) : p^(j+1) ∣ k := by
  obtain ⟨u,b,hb,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk.ne' p hp.ne_one
  have hbc := ((hp.coprime_iff_not_dvd.mpr hb).symm.pow_right v).dvd_of_dvd_mul_right
    ((dvd_mul_left b _).trans hd)
  have hle : j+1 ≤ u := by
    by_contra! h
    exact hn (by rw [mul_comm c];exact Nat.mul_dvd_mul (Nat.pow_dvd_pow p (by omega)) hbc)
  exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hle) _

/-- The number of indispensable classes at or above level j. -/
theorem Classes.level_bound (h : Classes P period) (hc : Covers P F N)
    (hi : ∀ g ∈ F, ∃ u, N ≤ u ∧ P g u ∧ ∀ z ∈ F, P z u → z = g)
    (hf : f ∈ F) (hp : p.Prime) (he : p^e ∣ period f)
    (j : ℕ) (hj : j < e) :
    (e-j)*(p-1) < (F.filter (fun g => p^(j+1) ∣ period g)).card := by
  obtain ⟨t,ht,hft,hu⟩ := hi f hf
  have hpos : 0 < ∏ g ∈ F, period g := Finset.prod_pos fun g hg => by
    obtain ⟨_,_,hh,_⟩ := hi g hg
    exact h.positive hh
  obtain ⟨v,c,hc',hv⟩ := Nat.exists_eq_pow_mul_and_not_dvd hpos.ne' p hp.ne_one
  rw [mul_comm] at hv
  have hk (z : ℕ) (hz : z ∈ F) : period z ∣ c*p^v :=
    hv ▸ Finset.dvd_prod_of_mem period hz
  have hit (x : Fin e × Fin (p-1)) : ∃ z : ↥(F.erase f),
      P z.val (t+gap c p x) := by
    obtain ⟨g,hg,hg'⟩ := hc _ (ht.trans (Nat.le_add_right _ (gap c p x)))
    have hn : g ≠ f := by
      rintro rfl
      have hm := h.same (x := 0) (y := gap c p x) (by simpa using hft) hg'
      exact outside hp hc' (he.trans (Nat.modEq_zero_iff_dvd.mp hm.symm))
    exact ⟨⟨g,Finset.mem_erase.mpr ⟨hn,hg⟩⟩,hg'⟩
  choose pick hhit using hit
  have hall (z : ↥(F.erase f)) (x : Fin e × Fin (p-1))
      (hh : P z.val (t+gap c p x)) (hd : period z.val ∣ gap c p x) : False := by
    obtain ⟨hn,hz⟩ := Finset.mem_erase.mp z.property
    exact hn (hu _ hz (h.back hd hh))
  have hinj : Function.Injective pick := by
    intro x y heq
    by_contra hn
    have hy := hhit y
    rw [← heq] at hy
    have hz := (Finset.mem_erase.mp (pick x).property).2
    exact (forced hp (hk _ hz) hn (h.same (hhit x) hy)).elim
      (hall _ x (hhit x)) (hall _ y hy)
  let G := F.filter (fun g => p^(j+1) ∣ period g)
  have hG : f ∈ G := Finset.mem_filter.mpr ⟨hf,(Nat.pow_dvd_pow p hj).trans he⟩
  let lift (x : Fin (e-j) × Fin (p-1)) : Fin e × Fin (p-1) :=
    (⟨x.1.val+j,by have := x.1.isLt;omega⟩,x.2)
  have hm (x : Fin (e-j) × Fin (p-1)) : (pick (lift x)).val ∈ G.erase f := by
    obtain ⟨hn,hz⟩ := Finset.mem_erase.mp (pick (lift x)).property
    refine Finset.mem_erase.mpr ⟨hn,Finset.mem_filter.mpr ⟨hz,?_⟩⟩
    apply needed hp (h.positive (hhit (lift x))) (hk _ hz)
    intro hd
    apply hall _ _ (hhit (lift x))
    apply dvd_mul_of_dvd_left
    exact hd.trans (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ (Nat.le_add_left _ _)))
  let select (x : Fin (e-j) × Fin (p-1)) : ↥(G.erase f) := ⟨_,hm x⟩
  have hi' : Function.Injective select := by
    intro x y hxy
    have heq : lift x = lift y := hinj (Subtype.ext (congrArg (fun z : ↥(G.erase f) => z.val) hxy))
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj heq
    exact Prod.ext (Fin.ext (Nat.add_right_cancel (congrArg Fin.val h₁))) h₂
  have hcard := Fintype.card_le_of_injective select hi'
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe,
    Finset.card_erase_of_mem hG] at hcard
  have := Finset.card_pos.mpr ⟨f,hG⟩
  change (e-j)*(p-1) < G.card
  omega

/-- A condition on level counts guarantees that every indispensable period divides L. -/
def Enough (period : ℕ → ℕ) (F : Finset ℕ) (L : ℕ) : Prop :=
  ∀ p e : ℕ, p.Prime → (∀ j < e,
    (e-j)*(p-1) < (F.filter (fun g => p^(j+1) ∣ period g)).card) → p^e ∣ L

theorem Classes.at_limit {L : ℕ} (h : Classes P period) (hc : Covers P F N)
    (hl : 0 < L) (hs : Enough period F L)
    (t : ℕ) : ∃ f ∈ F, P f t ∧ period f ∣ L := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases hh : ∃ f ∈ F, Covers P (F.erase f) N
    · obtain ⟨g,hg,hg'⟩ := hh
      obtain ⟨f,hf,ht⟩ := ih (F.erase g) (Finset.erase_ssubset hg) hg'
        (fun p e hp h' => hs p e hp fun j hj => (h' j hj).trans_le
          (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))))
      exact ⟨f,(Finset.mem_erase.mp hf).2,ht⟩
    have hirr (f : ℕ) (hf : f ∈ F) : ∃ u, N ≤ u ∧ P f u ∧ ∀ z ∈ F, P z u → z = f := by
      have he : ¬ Covers P (F.erase f) N := fun h' => hh ⟨f,hf,h'⟩
      unfold Covers at he
      push Not at he
      obtain ⟨u,hu,he⟩ := he
      have huniq (z : ℕ) (hz : z ∈ F) (hp : P z u) : z = f := by
        by_contra hn
        exact he _ (Finset.mem_erase.mpr ⟨hn,hz⟩) hp
      obtain ⟨z,hz,hp⟩ := hc u hu
      exact ⟨u,hu,huniq z hz hp ▸ hp,huniq⟩
    obtain ⟨f,hf,hu⟩ := hc (t+L*N)
      ((Nat.le_mul_of_pos_left _ hl).trans (Nat.le_add_left _ _))
    have hd := (Nat.dvd_iff_prime_pow_dvd_dvd _ (period f)).mpr
      (fun p e hp he => hs p e hp (h.level_bound hc hirr hf hp he))
    exact ⟨f,hf,h.back (dvd_mul_of_dvd_left hd N) hu,hd⟩

/-- A tail cover by at most K classes also covers the point t, using a
class whose period divides the explicit common multiple. -/
theorem Classes.at_point (h : Classes P period) (hc : Covers P F N) (hs : F.card ≤ K)
    (t : ℕ) : ∃ f ∈ F, P f t ∧ period f ∣ mass K := by
  apply h.at_limit hc (Nat.mul_pos (Nat.factorial_pos _) (pow_pos (by decide) _)) _ t
  intro p e hp h'
  rcases Nat.eq_zero_or_pos e with rfl | he
  · rw [pow_zero]
    exact one_dvd _
  have hh := h' 0 he
  rw [Nat.sub_zero] at hh
  exact prime_mass hp (hh.trans_le ((Finset.card_filter_le _ _).trans hs))

end DecimalFixedPoint.Span
