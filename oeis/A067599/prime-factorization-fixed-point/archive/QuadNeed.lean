import QuadSymbol

/-! # Four prime residues forced by the three subproducts -/

namespace DecimalFixedPoint.Quads

variable {p c R T U : ℕ}

private def closed (L : List ℕ) : Bool :=
  decide (1 ∈ L) && L.all fun x => L.all fun y => decide ((x*y)%80 ∈ L)

private theorem need {m : ℕ} (hm : 0 < m) (L : List ℕ) (hc : closed L)
    (hbad : m%80 ∉ L) : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p%80 ∉ L := by
  simp only [closed,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases he : m=1
    · subst m
      exact False.elim (hbad hc.1)
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
    by_cases hx : p%80 ∈ L
    · have hu : (m/p)%80 ∉ L := by
        intro hy
        have ht := hc.2 _ hy _ hx
        rw [←Nat.mul_mod,Nat.div_mul_cancel hd] at ht
        exact hbad ht
      obtain ⟨q,hq,hqm,hr⟩ := ih _ (Nat.div_lt_self hm hp.one_lt)
        (Nat.div_pos (Nat.le_of_dvd hm hd) hp.pos) hu
      exact ⟨q,hq,hqm.trans (Nat.div_dvd_of_dvd hd),hr⟩
    exact ⟨p,hp,hd,hx⟩

private def low := [1,3,9,13,27,31,37,39]
private def pos := [1,9,13,37,41,49,53,77]
private def oddSquare := [1,9,41,49]

def high := [41,43,49,53,67,71,77,79]
def minusA := [3,27,31,39]
def minusB := [7,11,19,23]
def plusC := [21,29]

set_option synthInstance.maxSize 2048 in
private def certificate (x : ℕ) : Bool :=
  decide (x%2=1 → x%5≠0 →
    (((x%8=1 ∨ x%8=7) ↔ (x%5=1 ∨ x%5=4)) →
      (x ∉ low → x ∈ high) ∧ (x ∉ pos → x%40 ∈ minusA)) ∧
    (((x%8=1 ∨ x%8=3) ↔ (x%5=1 ∨ x%5=4)) → x ∉ pos → x%40 ∈ minusB) ∧
    (x%4=1 ∧ (x%5=1 ∨ x%5=4) → x ∉ oddSquare → x%40 ∈ plusC))

private theorem checked : (List.range 80).all certificate := by decide +kernel

private theorem classes (hp : p.Prime) (hl : 100≤p) :
    (((p%8=1 ∨ p%8=7) ↔ (p%5=1 ∨ p%5=4)) →
      (p%80 ∉ low → p%80 ∈ high) ∧ (p%80 ∉ pos → p%40 ∈ minusA)) ∧
    (((p%8=1 ∨ p%8=3) ↔ (p%5=1 ∨ p%5=4)) → p%80 ∉ pos → p%40 ∈ minusB) ∧
    (p%4=1 ∧ (p%5=1 ∨ p%5=4) → p%80 ∉ oddSquare → p%40 ∈ plusC) := by
  have hc := List.all_eq_true.mp checked _ (List.mem_range.mpr (Nat.mod_lt p (by decide : 0<80)))
  simp only [certificate,decide_eq_true_eq,Nat.mod_mod_of_dvd p (by decide : 2 ∣ 80),
    Nat.mod_mod_of_dvd p (by decide : 5 ∣ 80), Nat.mod_mod_of_dvd p (by decide : 4 ∣ 80),
    Nat.mod_mod_of_dvd p (by decide : 8 ∣ 80),Nat.mod_mod_of_dvd p (by decide : 40 ∣ 80)] at hc
  have h₅ : ¬5 ∣ p := fun d =>
    (show (5:ℕ)≠1 by decide) ((Nat.dvd_prime hp).mp d |>.resolve_right (by omega))
  exact hc (by have := hp.eq_two_or_odd;omega) (by omega)

theorem Split.force (s : Split c R T U)
    (big : ∀ p : ℕ, p.Prime → p ∣ R*T*U → 100≤p) :
    (∃ p : ℕ, p.Prime ∧ p ∣ R ∧ p%80 ∈ high) ∧
    (∃ p : ℕ, p.Prime ∧ p ∣ R ∧ p%40 ∈ minusA) ∧
    (∃ p : ℕ, p.Prime ∧ p ∣ T ∧ p%40 ∈ minusB) ∧
    (∃ p : ℕ, p.Prime ∧ p ∣ U ∧ p%40 ∈ plusC) := by
  have hR := s.rm
  have hT := s.tm
  have hU := s.um
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨p,hp,hd,hm⟩ := need (show 0<R by omega) low (by decide +kernel)
      (by rw [hR];decide)
    have hl := big p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd T) U)
    exact ⟨p,hp,hd,((classes hp hl).1 (s.first_symbol hp hl hd)).1 hm⟩
  · obtain ⟨p,hp,hd,hm⟩ := need (show 0<R by omega) pos (by decide +kernel)
      (by rw [hR];decide)
    have hl := big p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd T) U)
    exact ⟨p,hp,hd,((classes hp hl).1 (s.first_symbol hp hl hd)).2 hm⟩
  · obtain ⟨p,hp,hd,hm⟩ := need (show 0<T by omega) pos (by decide +kernel)
      (by rw [hT];decide)
    have hl := big p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd R) U)
    exact ⟨p,hp,hd,(classes hp hl).2.1 (s.second_symbol hp hl hd) hm⟩
  obtain ⟨p,hp,hd,hm⟩ := need (show 0<U by omega) oddSquare (by decide +kernel)
    (by rw [hU];decide)
  have hl := big p hp (dvd_mul_of_dvd_right hd (R*T))
  exact ⟨p,hp,hd,(classes hp hl).2.2 (s.third_symbol hp hl hd) hm⟩

end DecimalFixedPoint.Quads
