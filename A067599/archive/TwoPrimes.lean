import FormalConjectures.OEIS.«67599»

/-!
# Fixed points of the decimal prime factor encoding with two distinct primes

This file imports the encoding from Google DeepMind's Formal Conjectures.
The two families are known sufficient conditions. We prove that together they
are necessary and sufficient in the two-prime case. The unrestricted problem
and the existence of a prime in either sequence remain open here.

* https://oeis.org/A067599
* https://lefttosolve.com/p/OeisA67599.conjecture
* https://github.com/blakestone-x/math/tree/9845063d610f626f1a72e297ab071f24d7f7cc7e/A067599
-/

namespace DecimalFixedPoint

namespace A67599Tail

private def upto (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f (n+1) && upto f n

private theorem use_upto {f : ℕ → Bool} {n i : ℕ}
    (hi : 1 ≤ i) (hin : i ≤ n) (h : upto f n = true) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [upto, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hin with h' | h'
    · exact h' ▸ h.1
    · exact ih (by omega) h.2

private def place (x : ℕ) : ℕ :=
  if x < 10 then 10 else if x < 100 then 100 else if x < 1000 then 1000 else 10000

private theorem place_correct {x : ℕ} (hx : 1 ≤ x) (hx' : x ≤ 3000) :
    10 ^ (Nat.digits 10 x).length = place x := by
  have h₀ := (Nat.lt_digits_length_iff (b := 10) (k := 0) (by decide) x).mpr
      (show 10 ^ 0 ≤ x by simpa)
  have h₁ := Nat.digits_length_le_iff (b := 10) (k := 1) (by decide) x
  have h₂ := Nat.digits_length_le_iff (b := 10) (k := 2) (by decide) x
  have h₃ := Nat.digits_length_le_iff (b := 10) (k := 3) (by decide) x
  have h₄ := Nat.digits_length_le_iff (b := 10) (k := 4) (by decide) x
  norm_num at h₁ h₂ h₃ h₄
  unfold place
  split
  · rw [show (Nat.digits 10 x).length = 1 by omega]
    decide
  split
  · rw [show (Nat.digits 10 x).length = 2 by omega]
    decide
  split
  · rw [show (Nat.digits 10 x).length = 3 by omega]
    decide
  · rw [show (Nat.digits 10 x).length = 4 by omega]
    decide

private def reject (p q u v : ℕ) : Bool :=
  (((p * place u + u) * place q + q) * 10 + v) != p^u*q^v

-- For v = 2 the even final digit forces p = 2. The integer root q = 9
-- is excluded separately by the primality hypothesis.
private def doubleCheck : Bool :=
  upto (fun u => upto (fun q => q < 3 || q == 9 || reject 2 q u 2)
    (3000 * u / 2^(u-1))) 15

private def higherCheck : Bool :=
  upto (fun q => q < 3 || upto (fun v => v < 3 || 1500*v < q^(v-1) ||
    upto (fun u => 1500*u*v < 2^(u-1)*q^(v-1) ||
     upto (fun p => p < 2 || reject p q u v) (q-1)) 15) 9) 116

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem doubleChecked : doubleCheck = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem higherChecked : higherCheck = true := by decide +kernel

end A67599Tail

open A67599Tail in
theorem last_eq_one {p q u v : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hlt : p < q)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hu' : u ≤ 15) (hv' : v ≤ 9)
    (bound : p ^ (u-1) * q ^ (v-1) ≤ 1500 * u * v)
    (he : ((p * 10 ^ (Nat.digits 10 u).length + u) * 10 ^ (Nat.digits 10 q).length + q) *
      10 ^ (Nat.digits 10 v).length + v = p ^ u * q ^ v) : v = 1 := by
  by_contra hv1
  have hp2 := hp.two_le
  have hq3 : 3 ≤ q := by omega
  have up : u ≤ p ^ (u-1) := by
    have h : u-1 < p ^ (u-1) := Nat.lt_pow_self (by omega)
    omega
  have qv : q ^ (v-1) ≤ 1500 * v := by
    apply Nat.le_of_mul_le_mul_left _ hu
    calc
      u * q ^ (v-1) ≤ p ^ (u-1) * q ^ (v-1) := Nat.mul_le_mul_right _ up
      _ ≤ 1500 * u * v := bound
      _ = u * (1500 * v) := by rw [Nat.mul_comm 1500, Nat.mul_assoc]
  have q3000 : q ≤ 3000 := by
    by_cases hv2 : v = 2
    · subst v
      simpa using qv
    · have hm := Nat.pow_le_pow_right (show q > 0 by omega) (show 2 ≤ v-1 by omega)
      nlinarith
  rw [place_correct hu (by omega), place_correct (by omega) q3000,
    Nat.digits_of_lt 10 v (by omega) (by omega)] at he
  simp only [List.length_singleton, pow_one] at he
  have no : reject p q u v = false := by simp [reject, he]
  by_cases hv2 : v = 2
  · subst v
    have h2 : 2 ∣ p ^ u * q ^ 2 := by rw [← he]; omega
    have heqp : p = 2 := by
      rcases Nat.prime_two.dvd_mul.mp h2 with h | h
      · exact (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
          (Nat.prime_two.dvd_of_dvd_pow h) |>.symm
      · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp
          (Nat.prime_two.dvd_of_dvd_pow h)
        omega
    subst p
    have nq : q ≠ 9 := by rintro rfl; exact (by decide : ¬Nat.Prime 9) hq
    have qr : q ≤ 3000 * u / 2^(u-1) := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      simp only [Nat.reduceSub, pow_one] at bound
      rw [Nat.mul_comm]
      omega
    have hd := doubleChecked
    unfold doubleCheck at hd
    have hucheck := use_upto hu hu' hd
    have h := use_upto (show 1 ≤ q by omega) qr hucheck
    simp [no, nq, Nat.not_lt.mpr hq3] at h
  · have q116 : q ≤ 116 := by
      have hm := Nat.pow_le_pow_right (show q > 0 by omega) (show 2 ≤ v-1 by omega)
      nlinarith
    have sm := le_trans (Nat.mul_le_mul_right (q^(v-1))
      (Nat.pow_le_pow_left hp2 (u-1))) bound
    have hh := higherChecked
    unfold higherCheck at hh
    have h := use_upto (show 1 ≤ q by omega) q116 hh
    simp only [decide_eq_false (Nat.not_lt.mpr hq3), Bool.false_or] at h
    have h' := use_upto hv hv' h
    simp only [decide_eq_false (show ¬v < 3 by omega), decide_eq_false (Nat.not_lt.mpr qv),
      Bool.false_or] at h'
    have h'' := use_upto hu hu' h'
    simp only [decide_eq_false (Nat.not_lt.mpr sm), Bool.false_or] at h''
    have hf := use_upto (show 1 ≤ p by omega) (show p ≤ q-1 by omega) h''
    simp [no, Nat.not_lt.mpr hp2] at hf



open OeisA67599

private theorem dedup_copies (x k : ℕ) (hk : 1 ≤ k) : (List.replicate k x).dedup = [x] := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [List.replicate_succ]
    by_cases h : k = 0
    · simp [h]
    · rw [List.dedup_cons_of_mem (by simp [h]), ih (by omega)]

theorem encode_pair {p q u v : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    a (p^u*q^v) =
      ((p * 10 ^ (Nat.digits 10 u).length + u) * 10 ^ (Nat.digits 10 q).length + q)
        * 10 ^ (Nat.digits 10 v).length + v := by
  have hn : 2 ≤ p^u*q^v :=
    (hp.two_le.trans (Nat.le_self_pow (by omega : u ≠ 0) p)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hq.pos _))
  have hs : (p^u*q^v).primeFactorsList = List.replicate u p ++ List.replicate v q := by
    have h := Nat.perm_primeFactorsList_mul (pow_ne_zero u hp.ne_zero) (pow_ne_zero v hq.ne_zero)
    rw [hp.primeFactorsList_pow, hq.primeFactorsList_pow] at h
    apply h.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm)
      (Nat.primeFactorsList_sorted _).pairwise
    simp [List.pairwise_append, List.pairwise_replicate, List.mem_replicate, hlt.le]
  have hd : List.Disjoint (List.replicate u p) (List.replicate v q) := by
    intro x hx hy
    exact hlt.ne ((List.mem_replicate.mp hx).2.symm.trans (List.mem_replicate.mp hy).2)
  simp only [a, if_neg (not_lt.mpr hn), hs, hd.dedup_append,
    dedup_copies p u hu, dedup_copies q v hv]
  simp [List.count_append, List.count_replicate, hlt.ne, hlt.ne', concatenateNats]

private theorem lower {p u : ℕ} (hp : 2 ≤ p) (hu : 1 ≤ u) : u ≤ p^(u-1) := by
  induction u with
  | zero => omega
  | succ u ih =>
    by_cases h : u = 0
    · simp [h]
    have h1 := ih (by omega)
    have h2 := Nat.mul_le_mul h1 hp
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ u)] at h2
    simpa using (show u + 1 ≤ p^u by omega)

private theorem exp_bound {p r k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k)
    (hbase : 1500 * (k+1) < p^k) (h : p^(r-1) ≤ 1500*r) : r ≤ k := by
  by_contra! hr
  have aux : ∀ j, k ≤ j → 1500*(j+1) < p^j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact hbase
    | succ j hj ih =>
      rw [pow_succ]
      have := Nat.mul_le_mul_left (p^j) hp
      omega
  have := aux (r-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at this
  omega

theorem pair_bounds {p q u v : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (he : a (p^u*q^v) = p^u*q^v) :
    u ≤ 15 ∧ v ≤ 9 ∧ p^(u-1) * q^(v-1) ≤ 1500 * u * v := by
  rw [encode_pair hp hq hlt hu hv] at he
  have h2 := hp.two_le
  have h3 : 3 ≤ q := by omega
  have hcut (x y : ℕ) : x * 10^(Nat.digits 10 y).length + y + 1 ≤
      (x+1) * 10^(Nat.digits 10 y).length := by
    rw [Nat.succ_mul]
    have := Nat.lt_base_pow_length_digits (m := y) (by decide : 1 < 10)
    omega
  have hb : p^(u-1) * q^(v-1) ≤ 1500 * u * v := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < p*q by positivity)
    have hu1 := (hcut p u).trans
      (Nat.mul_le_mul_left _ (Nat.base_pow_length_digits_le 10 u (by decide) (by omega)))
    have hq1 := (hcut _ q).trans
      (Nat.mul_le_mul hu1 (Nat.base_pow_length_digits_le 10 q (by decide) hq.ne_zero))
    have hv1 := (hcut _ v).trans
      (Nat.mul_le_mul hq1 (Nat.base_pow_length_digits_le 10 v (by decide) (by omega)))
    rw [he] at hv1
    calc
      _ = (p^(u-1)*p)*(q^(v-1)*q) := by ring
      _ = p^u*q^v := by rw [← pow_succ, ← pow_succ,
        Nat.sub_add_cancel hu, Nat.sub_add_cancel hv]
      _ ≤ _ := by
        have h4 := Nat.mul_le_mul_right (500*u*v*q) (show 2*(p+1) ≤ 3*p by omega)
        nlinarith only [h4, hv1]
  have hpu : 2^(u-1) ≤ 1500*u := by
    apply Nat.le_of_mul_le_mul_right _ hv
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left h2 _) (lower hq.two_le hv)).trans hb
  have hqv : 3^(v-1) ≤ 1500*v := by
    apply Nat.le_of_mul_le_mul_left _ hu
    exact (Nat.mul_le_mul (lower h2 hu) (Nat.pow_le_pow_left h3 _)).trans
      (hb.trans (by ring_nf; exact le_rfl))
  exact ⟨exp_bound (by decide) (by decide) (by decide) hpu,
    exp_bound (by decide) (by decide) (by decide) hqv, hb⟩
private def initialBlock (p u : ℕ) := p * 10 ^ (Nat.digits 10 u).length + u

private theorem short_list {p u : ℕ} (hp : p.Prime) (h2p : p ≠ 2) (h5 : p ≠ 5)
    (hu : 1 ≤ u) (hu' : u ≤ 15) (hb : p^(u-1) ≤ 1500*u)
    (lo : 10 * initialBlock p u + 10 < p^u) (hi : p^u ≤ 100 * initialBlock p u + 11)
    (hr : ∃ r : ℕ, 1 ≤ r ∧ r ≤ 2 ∧ (initialBlock p u + r + 1) % 3 = (p^u*r) % 3) :
    (p = 3 ∧ u = 6) ∨ (p = 3 ∧ u = 7) ∨ (p = 7 ∧ u = 4) := by
  obtain ⟨r, hr, hr', he⟩ := hr
  by_cases h1 : u = 1
  · subst u
    change 10 * (p*10+1) + 10 < p^1 at lo
    rw [pow_one] at lo
    omega
  by_cases h2 : u = 2
  · subst u
    have hn : p % 3 ≠ 0 := by
      intro h
      have hp3 := (hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by decide)
      subst p
      exact absurd lo (by decide)
    change (p*10+2 + r + 1) % 3 = (p^2*r) % 3 at he
    rw [Nat.mul_mod (p^2), Nat.pow_mod, Nat.add_mod, Nat.add_mod (p*10+2),
      Nat.add_mod (p*10), Nat.mul_mod p] at he
    rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h <;>
      interval_cases r <;> rw [h] at he <;> norm_num at he
  have h3 : 3 ≤ u := by omega
  have hp' : p < 68 := by
    by_contra! h
    have t := Nat.mul_le_mul (lower hp.two_le (show 1 ≤ u-2 by omega))
      (Nat.pow_le_pow_left h 2)
    rw [← pow_add, show u - 2 - 1 + 2 = u - 1 by omega] at t
    omega
  have check : ∀ i : Fin 68, ∀ j : Fin 16, ∀ k : Fin 3,
      let x := i.val
      let y := j.val
      let z := k.val
      3 ≤ y → 1 ≤ z → x.Prime → x ≠ 2 → x ≠ 5 →
      10 * initialBlock x y + 10 < x^y → x^y ≤ 100 * initialBlock x y + 11 →
      (initialBlock x y + z + 1) % 3 = (x^y*z) % 3 →
      (x = 3 ∧ y = 6) ∨ (x = 3 ∧ y = 7) ∨ (x = 7 ∧ y = 4) := by
    decide +kernel
  exact check ⟨p,hp'⟩ ⟨u,by omega⟩ ⟨r,by omega⟩ h3 hr hp h2p h5 lo hi he

private theorem residue {B C d t : ℕ} (ht : 10^t % B = 1)
    (he : (C*10^d+1) % B = 0) : (C*10^(d%t)+1) % B = 0 := by
  have h : 10^t ≡ 1 [MOD B] := by
    change 10^t % B = 1 % B
    rw [← ht, Nat.mod_mod]
  have g := (h.pow (d/t)).mul_right (10^(d%t))
  rw [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] at g
  exact Eq.trans ((g.mul_left C).add_right 1).symm he

set_option exponentiation.threshold 1000 in
set_option maxRecDepth 4096 in
private theorem cases719 (d : ℕ) (h : (360*10^d+1) % 719 = 0) : False := by
  have check : ∀ i : Fin 359, (360*10^i.val+1) % 719 ≠ 0 := by decide +kernel
  exact check ⟨d%359, Nat.mod_lt _ (by decide)⟩ (residue (by decide : 10^359 % 719 = 1) h)

set_option exponentiation.threshold 1000 in
set_option maxRecDepth 4096 in
private theorem cases2177 (d : ℕ) (h : (370*10^d+1) % 2177 = 0) : d % 930 = 666 := by
  have check : ∀ i : Fin 930, (370*10^i.val+1) % 2177 = 0 → i.val = 666 := by decide +kernel
  exact check ⟨d%930, Nat.mod_lt _ (by decide)⟩ (residue (by decide : 10^930 % 2177 = 1) h)

private theorem cases2391 (d : ℕ) (h : (740*10^d+1) % 2391 = 0) : d % 199 = 136 := by
  have check : ∀ i : Fin 199, (740*10^i.val+1) % 2391 = 0 → i.val = 136 := by decide +kernel
  exact check ⟨d%199, Nat.mod_lt _ (by decide)⟩ (residue (by decide : 10^199 % 2391 = 1) h)
private theorem restricted {p q u : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hu : 1 ≤ u) (hu' : u ≤ 15) (hb : p^(u-1) ≤ 1500*u)
    (he : a (p^u*q^1) = p^u*q^1) :
    (p = 3 ∧ u = 7 ∧ ∃ t : ℕ, 2177*q = 370*10^(666+930*t)+1) ∨
    (p = 7 ∧ u = 4 ∧ ∃ t : ℕ, 2391*q = 740*10^(136+199*t)+1) := by
  rw [encode_pair hp hq hlt hu (by decide)] at he
  let d := (Nat.digits 10 q).length
  rw [pow_one q] at he
  change (initialBlock p u * 10^d + q)*10+1 = p^u*q at he
  have hnd : ¬p ∣ 10 := by
    intro h
    have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_right h _)).mp
      (he.symm ▸ (dvd_mul_of_dvd_left (dvd_pow_self p (by omega : u ≠ 0)) q))
    exact hp.not_dvd_one h1
  have h2 : p ≠ 2 := by rintro rfl; exact hnd (by decide)
  have h5 : p ≠ 5 := by rintro rfl; exact hnd (by decide)
  have hpp := hp.two_le
  have hq3 : 3 < q := by omega
  have hq0 := hq.pos
  have lo : 10 * initialBlock p u + 10 < p^u := by
    refine Nat.lt_of_mul_lt_mul_right (show (10 * initialBlock p u + 10)*q < p^u*q from ?_)
    have h := Nat.mul_le_mul_left (initialBlock p u)
      (Nat.lt_base_pow_length_digits (m := q) (by decide : 1 < 10)).le
    change initialBlock p u*q ≤ initialBlock p u*10^d at h
    nlinarith only [h, he]
  have hi : p^u ≤ 100 * initialBlock p u + 11 := by
    apply Nat.le_of_mul_le_mul_right _ hq0
    have h := Nat.mul_le_mul_left (initialBlock p u)
      (Nat.base_pow_length_digits_le 10 q (by decide) hq.ne_zero)
    change initialBlock p u*10^d ≤ initialBlock p u*(10*q) at h
    nlinarith only [h, he, hq3]
  have hr : ∃ r : ℕ, 1 ≤ r ∧ r ≤ 2 ∧
      (initialBlock p u + r + 1) % 3 = (p^u*r) % 3 := by
    have hn : q % 3 ≠ 0 := by
      intro h
      have := hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
      omega
    refine ⟨q%3, by omega, by omega, ?_⟩
    have ht : 10 ≡ 1 [MOD 3] := by decide
    have hd := ht.pow d
    rw [one_pow] at hd
    have hf := (((hd.mul_left (initialBlock p u)).add
      (Nat.mod_modEq q 3).symm).mul ht).add_right 1
    rw [he, mul_one, mul_one] at hf
    exact hf.symm.trans ((Nat.mod_modEq q 3).symm.mul_left (p^u))
  rcases short_list hp h2 h5 hu hu' hb lo hi hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · change (36*10^d+q)*10+1 = 729*q at he
    exact (cases719 d (by rw [show 360*10^d+1 = 719*q by omega, Nat.mul_mod_right])).elim
  · change (37*10^d+q)*10+1 = 2187*q at he
    have h : 2177*q = 370*10^d+1 := by omega
    have hm := cases2177 d (by rw [← h, Nat.mul_mod_right])
    exact Or.inl ⟨rfl,rfl,d/930, by rw [← hm, Nat.mod_add_div]; exact h⟩
  · change (74*10^d+q)*10+1 = 2401*q at he
    have h : 2391*q = 740*10^d+1 := by omega
    have hm := cases2391 d (by rw [← h, Nat.mul_mod_right])
    exact Or.inr ⟨rfl,rfl,d/199, by rw [← hm, Nat.mod_add_div]; exact h⟩

private theorem digits_of_equation {q d B C : ℕ} (hd : 1 ≤ d) (h1 : C+1 < B)
    (h2 : B ≤ 10*C) (he : B*q = C*10^d+1) : (Nat.digits 10 q).length = d := by
  have lo : 10^(d-1) ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < B)
    have h := Nat.mul_le_mul_right (10^(d-1)) h2
    rw [mul_comm 10 C, mul_assoc, ← pow_succ', Nat.sub_add_cancel hd] at h
    omega
  have hi : q < 10^d := by
    refine Nat.lt_of_mul_lt_mul_left (show B*q < B*10^d from ?_)
    have h := Nat.mul_le_mul_right (10^d) (show C+1+1 ≤ B from h1)
    rw [Nat.succ_mul, Nat.succ_mul] at h
    have hp : 0 < 10^d := by positivity
    omega
  have hl := (Nat.lt_digits_length_iff (b := 10) (k := d-1) (by decide) q).mpr lo
  have hh := (Nat.digits_length_le_iff (b := 10) (k := d) (by decide) q).mpr hi
  omega
/-- For exactly two distinct primes the two stated families exhaust the possibilities. -/
theorem classify {p q u v : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hu : 1 ≤ u) (hv : 1 ≤ v) :
    a (p^u*q^v) = p^u*q^v ↔ v = 1 ∧
      ((p = 3 ∧ u = 7 ∧ ∃ t : ℕ, 2177*q = 370*10^(666+930*t)+1) ∨
       (p = 7 ∧ u = 4 ∧ ∃ t : ℕ, 2391*q = 740*10^(136+199*t)+1)) := by
  constructor
  · intro he
    obtain ⟨ha,hb,hc⟩ := pair_bounds hp hq hlt hu hv he
    have hv1 := last_eq_one hp hq hlt hu hv ha hb hc
      ((encode_pair hp hq hlt hu hv).symm.trans he)
    subst v
    exact ⟨rfl, restricted hp hq hlt hu ha (by simpa using hc) he⟩
  · rintro ⟨rfl, h⟩
    rw [encode_pair hp hq hlt hu hv, pow_one q]
    rcases h with ⟨rfl,rfl,t,ht⟩ | ⟨rfl,rfl,t,ht⟩
    · change (37 * 10^(Nat.digits 10 q).length + q)*10 + 1 = 2187*q
      rw [digits_of_equation (by omega) (by decide) (by decide) ht]
      omega
    · change (74 * 10^(Nat.digits 10 q).length + q)*10 + 1 = 2401*q
      rw [digits_of_equation (by omega) (by decide) (by decide) ht]
      omega

private theorem quotient_eq {B C s h : ℕ} (t : ℕ) (hr : 10^h ≡ 1 [MOD B])
    (hs : C*10^s+1 ≡ 0 [MOD B]) : B*((C*10^(s+h*t)+1)/B) = C*10^(s+h*t)+1 := by
  apply Nat.mul_div_cancel'
  have hh := (hr.pow t).mul_left (10^s)
  rw [← pow_mul, ← pow_add, one_pow, mul_one] at hh
  exact Nat.modEq_zero_iff_dvd.mp (((hh.mul_left C).add_right 1).trans hs)

/-- Equivalence with primality in two explicit sequences, including sufficiency. -/
theorem pair_iff :
    (∃ p q u v : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ 1 ≤ u ∧ 1 ≤ v ∧
      a (p^u*q^v) = p^u*q^v) ↔
    (∃ t : ℕ, ((370*10^(666+930*t)+1)/2177).Prime) ∨
    (∃ t : ℕ, ((740*10^(136+199*t)+1)/2391).Prime) := by
  constructor
  · rintro ⟨p,q,u,v,hp,hq,hlt,hu,hv,he⟩
    rcases (classify hp hq hlt hu hv).mp he with ⟨_,h⟩
    rcases h with ⟨_,_,t,ht⟩ | ⟨_,_,t,ht⟩
    · exact Or.inl ⟨t, by rwa [← ht, Nat.mul_div_cancel_left q (by decide)]⟩
    · exact Or.inr ⟨t, by rwa [← ht, Nat.mul_div_cancel_left q (by decide)]⟩
  · rintro (⟨t,hq⟩ | ⟨t,hq⟩)
    · let q := (370*10^(666+930*t)+1)/2177
      have he : 2177*q = 370*10^(666+930*t)+1 :=
        quotient_eq t (by decide +kernel) (by decide +kernel)
      have hv := Nat.pow_le_pow_right (by decide : 0 < 10) (show 2 ≤ 666+930*t by omega)
      have hlt : 3 < q := by omega
      have hp : Nat.Prime 3 := by decide
      exact ⟨3,q,7,1,hp,hq,hlt,by decide,by decide,
        (classify hp hq hlt (by decide) (by decide)).mpr
          ⟨rfl,Or.inl ⟨rfl,rfl,t,he⟩⟩⟩
    · let q := (740*10^(136+199*t)+1)/2391
      have he : 2391*q = 740*10^(136+199*t)+1 :=
        quotient_eq t (by decide +kernel) (by decide +kernel)
      have hv := Nat.pow_le_pow_right (by decide : 0 < 10) (show 2 ≤ 136+199*t by omega)
      have hlt : 7 < q := by omega
      have hp : Nat.Prime 7 := by decide
      exact ⟨7,q,4,1,hp,hq,hlt,by decide,by decide,
        (classify hp hq hlt (by decide) (by decide)).mpr
          ⟨rfl,Or.inr ⟨rfl,rfl,t,he⟩⟩⟩

end DecimalFixedPoint
