import Window
import AffineBlocks

/-! # A repeated word in the final prime either stops or reveals the period -/

namespace DecimalFixedPoint.Progression

open DecimalFixedPoint.Affine

variable {m q w i f t P W : ℕ}

private theorem suffix (P W f t : ℕ) :
    copies P W f (t+1) ≡ copies P W f t [MOD 10^(f*t)] := by
  induction t with
  | zero => simp [Nat.ModEq,Nat.mod_one]
  | succ t ih =>
    rw [Nat.mul_succ,pow_add,mul_comm (10^(f*t))]
    change copies P W f (t+1)*10^f+W ≡ copies P W f t*10^f+W [MOD 10^f*10^(f*t)]
    have hv := (Nat.ModEq.mul_left_cancel_iff' (by positivity : 10^f ≠ 0)).mpr ih
    rw [mul_comm _ (copies P W f (t+1)),mul_comm _ (copies P W f t)] at hv
    exact hv.add_right _

theorem run_bound (hm : 2 ≤ m) (hq : q.Prime) (hmax : ∀ p ∈ m.primeFactors, p < q)
    (he : OeisA67599.a (m*q) = m*q) (hb : m-10 < 10^w*Nat.gcd (m-10) 9)
    (hf : 0 < f) (hW : W < 10^f)
    (hr : q/10^i = copies P W f t) (hn : i+f*t ≤ (Nat.digits 10 q).length) :
    f*t < f+w ∨ (0 < i ∧ period m ∣ f) := by
  rcases t with _ | t
  · left; simp; omega
  by_cases hl : f*(t+1) < f+w
  · exact .inl hl
  right
  rw [Nat.mul_succ] at hl hn
  have hh := (last_prime_iff hm hq hmax).mp he
  have hd : fits m (Nat.digits 10 q).length := ⟨q,hh.symm⟩
  have ht : (m-10)*q ≡ 1 [MOD 10^(Nat.digits 10 q).length] := by
    rw [hh,shift,mul_comm _ (10^_)]
    exact Nat.ModEq.modulus_mul_add
  have hw : window q w i = window q w (i+f) := by
    unfold window
    rw [pow_add,← Nat.div_div_eq_div_mul,hr]
    have hv : copies P W f (t+1) / 10^f = copies P W f t := by
      rw [copies,add_comm,Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt hW,zero_add]
    rw [hv]
    exact (suffix P W f t).of_dvd (pow_dvd_pow _ (by omega))
  have hz := (window_iff ht (coprime hd) hb (by omega : i < i+f) (by omega)).mp hw
  rwa [Nat.add_sub_cancel_left] at hz

theorem runs_bound {s : ℕ} {I F T : Fin s → ℕ}
    (hm : 2 ≤ m) (hq : q.Prime) (hmax : ∀ p ∈ m.primeFactors, p < q)
    (he : OeisA67599.a (m*q) = m*q) (hb : m-10 < 10^w*Nat.gcd (m-10) 9)
    (hr : ∀ j, 0 < F j ∧ I j + F j*T j ≤ (Nat.digits 10 q).length ∧
      ∃ P W, W < 10^(F j) ∧ q / 10^(I j) = copies P W (F j) (T j))
    (hn : (Nat.digits 10 q).length = ∑ j, F j*T j) :
    period m ≤ ∑ j, F j ∨ (Nat.digits 10 q).length ≤ (∑ j, F j) + s*(w-1) := by
  by_cases hh : period m ≤ ∑ j, F j
  · exact .inl hh
  right
  have hv (j : Fin s) : F j*T j ≤ F j + (w-1) := by
    obtain ⟨hf,hi,P,W,hW,heq⟩ := hr j
    rcases run_bound hm hq hmax he hb hf hW heq hi with hl|⟨_,hl⟩
    · omega
    exact (hh ((Nat.le_of_dvd hf hl).trans
      (Finset.single_le_sum (f:=F) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))).elim
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hv j)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul] at hsum
  exact hn.trans_le hsum

end DecimalFixedPoint.Progression
