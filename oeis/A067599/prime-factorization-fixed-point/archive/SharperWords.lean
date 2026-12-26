import LocalHeight

/-! # Improved word lengths for prime powers and arbitrary prefixes -/

namespace DecimalFixedPoint.Affine

variable {p r q u P W s i j f k t M d n ℓ : ℕ}

theorem last_two_word (hm : 2 ≤ M) (hr : r.Prime) (hq : q.Prime)
    (hrq : r < q) (hb : ∀ v ∈ M.primeFactors, v < r)
    (ha : OeisA67599.a (M*r*q)=M*r*q)
    (hA : OeisA67599.a M%5=2 ∨ OeisA67599.a M%5=3)
    (ho : d%2=1) (ht : j+(Nat.digits 10 q).length=i+(Nat.digits 10 r).length*d)
    (hw : 0<f) (hp : P<10^n) (hW : W<10^f) (hs : s<10^ℓ)
    (hstart : 0<P ∨ 0<W) (he : r=copies P W f t*10^ℓ+s)
    (hlen : (Nat.digits 10 r).length=n+f*t+ℓ) :
    (Nat.digits 10 r).length ≤ max i j+
      ((Nat.digits 10 (M+10)).length+(n+f+ℓ))*(d+1)+1 :=
  word_bound hm hr hq hrq hb ha (by omega) ht (.inr (fail_of_digit hA ho))
    hw hp hW hs hstart he hlen

theorem of_power (hc : jobs.accept = true)
    (hp : p.Prime) (hr : r.Prime) (hq : q.Prime) (hpr : p < r) (hrq : r < q)
    (hu : 1 ≤ u) (ha : OeisA67599.a (p^u*r*q) = p^u*r*q)
    (hd : 1≤d)
    (ht : j+(Nat.digits 10 q).length=i+(Nat.digits 10 r).length*d)
    (hw : 0<f) (hP : P<10^n) (hW : W<10^f) (hs : s<10^ℓ)
    (hstart : 0<P ∨ 0<W) (he : r=copies P W f t*10^ℓ+s)
    (hlen : (Nat.digits 10 r).length=n+f*t+ℓ) :
    shift r < 11*10^(max i j)*((p^u+10)*10^(n+f+ℓ))^(d+1) := by
  obtain ⟨hm,_,lo,hf,hdv⟩ := data hc hp hr hq hpr hrq hu ha
  have hmax (x : ℕ) (hx : x ∈ (p^u).primeFactors) : x < r := by
    have hx' := Nat.prime_of_mem_primeFactors hx
    exact ((Nat.prime_dvd_prime_iff_eq hx' hp).mp
      (hx'.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hx))).trans_lt hpr
  obtain ⟨_,_,_,_,hco,_⟩ := last_two_info (by omega : 2≤p^u) hr hq hrq hmax ha
  obtain ⟨a,c,b,h,hpos,ha',hb',hc'⟩ := description hw hP hW hs hstart he hlen
  refine sharper hm lo hr.pos hco hdv ?_ h hpos ha' hb' hc' (nonzero hf (by omega) hd
    (Nat.mul_pos (by omega) hpos))
  unfold shift
  rw [← pow_mul,← pow_add,← pow_add,ht]

theorem equal_of_power (hc : jobs.accept = true)
    (hp : p.Prime) (hr : r.Prime) (hq : q.Prime) (hpr : p < r) (hrq : r < q)
    (hu : 1 ≤ u) (ha : OeisA67599.a (p^u*r*q) = p^u*r*q)
    (ht : (Nat.digits 10 q).length=(Nat.digits 10 r).length)
    (hw : 0<f) (hP : P<10^n) (hW : W<10^f) (hs : s<10^ℓ)
    (hstart : 0<P ∨ 0<W) (he : r=copies P W f t*10^ℓ+s)
    (hlen : (Nat.digits 10 r).length=n+f*t+ℓ) :
    (Nat.digits 10 r).length ≤ 2*(n+f+ℓ)+21 := by
  have h := of_power (d:=1) (i:=0) (j:=0) hc hp hr hq hpr hrq hu ha
    (by decide) (by rw [ht,mul_one]) hw hP hW hs hstart he hlen
  obtain ⟨_,hm,_⟩ := data hc hp hr hq hpr hrq hu ha
  have h' : shift r < 10^(2*(n+f+ℓ)+22) := by
    apply lt_of_lt_of_le h
    simp only [max_self,pow_zero,mul_one,mul_pow,← mul_assoc]
    have h₁ : 11*(p^u+10)^(1+1) ≤ 10^22 :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show p^u+10≤2*10^10 by omega) _)).trans
        (by decide)
    rw [add_comm (2*(n+f+ℓ)),pow_add 10 22,mul_comm 2, pow_mul 10 (n+f+ℓ)]
    exact Nat.mul_le_mul_right _ h₁
  by_contra! hb
  exact h'.not_ge (Nat.pow_le_pow_right (by decide : 0<10) (by omega))

#print axioms last_two_word
#print axioms of_power

end DecimalFixedPoint.Affine
