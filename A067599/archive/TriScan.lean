import TriData

/-!
# Exhaustiveness of the bounded prefix search

Each large interval of r is either discarded by a monotone inequality
or split into two smaller intervals. At a leaf we apply only necessary
conditions proved in the main theorem.
-/

namespace DecimalFixedPoint.Tri

inductive Jobs where
  | single (b : Bool) (cost : ℕ)
  | pair (l r : Jobs)

def Jobs.accept : Jobs → Bool
  | .single b _ => b
  | .pair l r => l.accept && r.accept

theorem Jobs.split {l r : Jobs} (hl : l.accept = true) (hr : r.accept = true) :
    (Jobs.pair l r).accept = true :=
  (Bool.and_eq_true _ _).mpr ⟨hl,hr⟩

def rowJobs : Tree → Jobs
  | .leaf => .single true 0
  | .node _ a l r =>
    let top := match a with
      | .no _ _ => Jobs.single true 0
      | .yes w => Jobs.single w.valid (1000 + (w.ps.map Nat.sqrt).sum)
    .pair top (.pair (rowJobs l) (rowJobs r))

theorem rowJobs_valid (t : Tree) : (rowJobs t).accept = t.valid := by
  induction t with
  | leaf => rfl
  | node m a l r ih₁ ih₂ =>
    cases a <;> simp only [rowJobs,Jobs.accept,Tree.valid,ih₁,ih₂,Bool.and_assoc]

def budget (u : ℕ) := 20000*(if u < 10 then 10 else 100)

def test (t : Tree) (p u v r : ℕ) : Bool :=
  let m := p^u*r^v
  let c := coeff p u r v
  if 7 ≤ r ∧ r%2 = 1 ∧ c+10 < m ∧ m-10 ≤ 10*c ∧
      (m-10).gcd c = 1 ∧ (c+1) % (m-10).gcd 9 = 0 ∧ primeTest r = true then
    covered t m c p u r v
  else true

def sweep (t : Tree) (p u v : ℕ) : ℕ → ℕ → Jobs
  | 0, a => .single (test t p u v a) 1
  | k+1, a =>
    if budget u < p^(u-1)*a^(v-1) then .single true 1
    else .pair (sweep t p u v k a) (sweep t p u v k (a+2^k))

def checkAll (f : ℕ → Jobs) : ℕ → Jobs
  | 0 => .single true 0
  | n+1 => .pair (f (n+1)) (checkAll f n)

def scan (t : Tree) : Jobs :=
  checkAll (fun p =>
    if 3 ≤ p ∧ p ≠ 5 ∧ primeTest p = true then
      checkAll (fun u =>
        checkAll (fun v =>
          if 2 ≤ v ∧ (2 ≤ u ∨ 3 ≤ v) then sweep t p u v 17 (p+1)
          else .single true 1) 7) 12
    else .single true 1) 447

private theorem checkAll_apply {f : ℕ → Jobs} {n a : ℕ} (h : (checkAll f n).accept = true)
    (ha : 1 ≤ a) (han : a ≤ n) : (f a).accept = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [checkAll,Jobs.accept,Bool.and_eq_true] at h
    rcases han.eq_or_lt with he | he
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

private theorem sweep_apply {t : Tree} {p u v r k a : ℕ}
    (h : (sweep t p u v k a).accept = true) (ha : a ≤ r) (hb : r < a+2^k)
    (hc : p^(u-1)*r^(v-1) ≤ budget u) : test t p u v r = true := by
  induction k generalizing a with
  | zero =>
    have he : r = a := by omega
    subst r
    exact h
  | succ k ih =>
    rw [sweep] at h
    split at h
    · rename_i hbig
      exact (hbig.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)).trans hc)).elim
    rw [Jobs.accept,Bool.and_eq_true] at h
    obtain ⟨h₁,h₂⟩ := h
    rw [pow_succ] at hb
    rcases lt_or_ge r (a+2^k) with hr | hr
    · exact ih h₁ ha hr
    · exact ih h₂ hr (by omega)

theorem scan_sound {t : Tree} {p u r v : ℕ} (hs : (scan t).accept = true)
    (hp : p.Prime) (hr : r.Prime) (hpr : p < r) (hp3 : 3 ≤ p) (hp5 : p ≠ 5)
    (hp' : p ≤ 447) (hr7 : 7 ≤ r) (hr' : r < 100000)
    (hu : 1 ≤ u) (hu' : u ≤ 12) (hv : 2 ≤ v) (hv' : v ≤ 7) (hrep : 2 ≤ u ∨ 3 ≤ v)
    (hcut : p^(u-1)*r^(v-1) ≤ budget u) (hlo : coeff p u r v+10 < p^u*r^v)
    (hhi : p^u*r^v-10 ≤ 10*coeff p u r v)
    (hg : (p^u*r^v-10).gcd (coeff p u r v) = 1)
    (h9 : (coeff p u r v+1) % (p^u*r^v-10).gcd 9 = 0) :
    covered t (p^u*r^v) (coeff p u r v) p u r v = true := by
  have h₁ := checkAll_apply hs (show 1 ≤ p by omega) hp'
  rw [if_pos ⟨hp3,hp5,primeTest_iff.mpr ⟨hp,by omega⟩⟩] at h₁
  have hmid := checkAll_apply h₁ hu hu'
  have h₂ := checkAll_apply hmid (show 1 ≤ v by omega) hv'
  rw [if_pos ⟨hv,hrep⟩] at h₂
  have h := sweep_apply h₂ hpr (by omega) hcut
  have hr2 := hr.eq_two_or_odd.resolve_left (by omega)
  unfold test at h
  dsimp only at h
  rwa [if_pos ⟨hr7,hr2,hlo,hhi,hg,h9,primeTest_iff.mpr ⟨hr,by omega⟩⟩] at h

end DecimalFixedPoint.Tri
