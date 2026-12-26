import FewCover

/-! # Excluding every period coprime to specified primes by a finite certificate -/

namespace DecimalFixedPoint.Span

variable {m n f v k h p j : ℕ}

theorem safe.mul (hx : safe m h k) (hy : safe n h k) : safe (m*n) h k := by
  intro b hd he
  have hc : b.Coprime m :=
    hx _ (Nat.gcd_dvd_right _ _) (he.of_dvd (Nat.gcd_dvd_left _ _))
  exact hy b (hc.dvd_of_dvd_mul_left hd) he

private theorem ord {e : ℕ} :
    orderOf ((10:ZMod f)^h) ∣ e ↔ 10^(h*e) ≡ 1 [MOD f] := by
  rw [orderOf_dvd_iff_pow_eq_one,← pow_mul,← ZMod.natCast_eq_natCast_iff]
  simp

theorem safe.coprime (hv : safe n h v) (hp : 10^(h*(p*v)) ≡ 1 [MOD n])
    (hk : k.Coprime p) : safe n h k := by
  intro b hd he
  apply hv b hd
  have hu := ord.mpr (hp.of_dvd hd)
  exact ord.mp ((hk.of_dvd_left (ord.mpr he)).dvd_of_dvd_mul_left hu)

theorem safe.check (hn : k.Coprime p)
    (hh : calcPow n j 1 (h*(p*v)) = 1%n ∧ 0 < n ∧
      Nat.gcd n (calcPow n j 1 (h*v)+n-1) = 1) :
    safe n h k := by
  refine (proveSafe n h v j (h*v) _ rfl rfl hh.2).coprime ?_ hn
  have ht := hh.1
  rw [calcPow_eq,one_pow,one_mul] at ht
  exact ht

end DecimalFixedPoint.Span
