import BalanceData

/-! # A denominator for the gap, including the undescribed final prime -/

namespace DecimalFixedPoint.Balance

def Whole (n : ℕ) (x : ℝ) : Prop := ∃ k : ℤ, (n:ℝ)*x = k

variable {m n X P C s q A : ℕ} {x y u v L t : ℝ} {j : Block} {l : List Block}

theorem Whole.nat (n k : ℕ) : Whole n k :=
  ⟨(n:ℤ)*k, by push_cast; rfl⟩

theorem Whole.expand (h : Whole n x) (hd : n ∣ m) : Whole m x := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨d,rfl⟩ := hd
  refine ⟨(d:ℤ)*k,?_⟩
  push_cast
  rw [← hk]
  ring

theorem Whole.mul (h : Whole n x) (h' : Whole m y) : Whole (n*m) (x*y) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨j,hj⟩ := h'
  exact ⟨k*j,by push_cast; rw [← hk,← hj]; ring⟩

theorem Whole.add (h : Whole n x) (h' : Whole n y) : Whole n (x+y) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨j,hj⟩ := h'
  exact ⟨k+j,by push_cast; rw [← hk,← hj]; ring⟩

theorem Whole.sub (h : Whole n x) (h' : Whole n y) : Whole n (x-y) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨j,hj⟩ := h'
  exact ⟨k-j,by push_cast; rw [← hk,← hj]; ring⟩

theorem Whole.one_le (hn : 0 < n) (hx : 0 < x) (h : Whole n x) : 1 ≤ (n:ℝ)*x := by
  obtain ⟨k,hk⟩ := h
  have ht : (0:ℝ) < k := by rw [← hk]; positivity
  have hi : 0 < k := by exact_mod_cast ht
  rw [hk]
  exact_mod_cast (show 1 ≤ k by omega)

theorem Fit.main_whole (h : Fit X j) : Whole j.c (main j) := by
  have hc : (0:ℝ) < j.c := by exact_mod_cast h.bot
  exact ⟨j.a,by unfold main;push_cast;field_simp⟩

theorem Fit.change_whole (h : Fit X j) (hx : 0 < X) : Whole (j.a*X) (changeAt X j) := by
  have ht : (0:ℝ) < j.a := by exact_mod_cast h.top
  exact ⟨j.b,by unfold changeAt;push_cast;field_simp⟩

theorem Good.sum_whole (h : Good X l) (hx : 0 < X) :
    Whole (tops l*X) (errors X l).sum := by
  induction l with
  | nil => exact ⟨0,by norm_num [errors]⟩
  | cons j l ih =>
    change Whole (j.a*tops l*X) (changeAt X j + (errors X l).sum)
    exact ((h.head.change_whole hx).expand ⟨tops l,by ring⟩).add
      ((ih h.tail).expand ⟨j.a,by ring⟩)

theorem gap_whole (hx : 0 < X) (hL : L=A+u) (hu : Whole C u)
    (hv : Whole (m*P*C) v) (h₁ : Whole (P*X) x) (h₂ : Whole (P*X) y)
    (ht : (m:ℝ)*P*q = 10^(s+1)*C*X*L*(1+t)) :
    Whole (10^(s+1)*m*P*C*X) (L*(y+t)-u*x-(1+v)*(1/(10*X:ℝ))) := by
  have hA : Whole C L := hL.symm ▸ (Whole.nat C A).add hu
  have hs : Whole (10^(s+1)*C*X) (L*(1+t)) := by
    refine ⟨(m:ℤ)*P*q,?_⟩
    push_cast
    rw [ht]
    ring
  have h₀ : Whole (10*X) (1/(10*X:ℝ)) :=
    ⟨1,by push_cast;field_simp⟩
  have he : Whole (m*P*C) (1+v) := by simpa using (Whole.nat (m*P*C) 1).add hv
  rw [show L*(y+t) = L*y+L*(1+t)-L by ring]
  apply Whole.sub
  · apply Whole.sub
    · apply Whole.sub
      · exact ((hA.mul h₂).expand ⟨10^(s+1)*m,by ring⟩).add
          (hs.expand ⟨m*P,by ring⟩)
      · exact hA.expand ⟨10^(s+1)*m*P*X,by ring⟩
    · exact (hu.mul h₁).expand ⟨10^(s+1)*m,by ring⟩
  · exact (he.mul h₀).expand ⟨10^s,by ring⟩

end DecimalFixedPoint.Balance
