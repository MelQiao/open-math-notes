import Crossing

/-!
# Reading a middle section, with arbitrary multiplicities

The sizes of the prime and exponent fields suffice. The reader only
has to be correct on words produced by the original factorization.
-/

namespace DecimalFixedPoint.Batch.Decimal

open OeisA67599 Tail DecimalFixedPoint.Odd Counting

abbrev Shape := List (ℕ × ℕ)

def shape (n : ℕ) (l : List ℕ) : Shape :=
  l.map (fun p => (shift p, shift (n.factorization p)))

def size (s : Shape) := (s.map fun w => w.1 * w.2).prod

def decode : Shape → ℕ → ℕ
  | [], _ => 1
  | (_,e)::s, a =>
    let t := a / size s
    (t / e)^(t % e) * decode s (a % size s)

theorem size_shape (n : ℕ) (l : List ℕ) : size (shape n l) = space n l := by
  unfold size shape
  rw [List.map_map]
  rfl

theorem small (n : ℕ) (l : List ℕ) : code n l < space n l := by
  simpa only [code,space,zero_add,one_mul] using blocks_lt n l 0

theorem code_append (n : ℕ) (l t : List ℕ) :
    code n (l ++ t) = code n l * space n t + code n t := by
  have hf (a : ℕ) : fill n t a = a * space n t + code n t := by
    induction t generalizing a with
    | nil => simp [space,fill,code]
    | cons q t ih =>
      have hb (b : ℕ) : fill n (q::t) b =
          fill n t ((b*shift q+q)*shift (n.factorization q)+n.factorization q) := by
        simp [fill,concatenateNats,shift]
      change fill n (q :: t) a = a * (width n q * space n t) + fill n (q::t) 0
      rw [hb,hb,ih,ih,width]
      ring
  simpa only [code,fill,List.flatMap_append,List.foldl_append] using hf (code n l)

theorem read (n : ℕ) (l : List ℕ) : decode (shape n l) (code n l) = value n l := by
  induction l with
  | nil => simp [shape,decode,value]
  | cons p l ih =>
    have h := code_append n [p] l
    have hh : code n [p] = p*shift (n.factorization p)+n.factorization p := by
      simp [code,concatenateNats,shift]
    rw [hh,List.singleton_append] at h
    have hd {x y z : ℕ} (hz : y < z) : (x*z+y)/z = x := by
      rw [add_comm,Nat.add_mul_div_right _ _ ((Nat.zero_le _).trans_lt hz),
        Nat.div_eq_of_lt hz,zero_add]
    have hm {x y z : ℕ} (hz : y < z) : (x*z+y)%z = y := by
      rw [add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hz]
    change decode ((shift p,shift (n.factorization p))::shape n l) (code n (p::l)) =
      p^n.factorization p * value n l
    rw [h,decode,size_shape]
    simp only [hd (small n l),hm (small n l),hd (lt_shift _),hm (lt_shift _),ih]

variable {n x u : ℕ} {l t r : List ℕ}

/-- Decomposition into prefix, middle, and terminal sections of a solution. -/
structure Split (n x u : ℕ) (l t r : List ℕ) : Prop where
  lower : 2 ≤ n
  fixed : a n = n
  primes : n.primeFactorsList.dedup = (l ++ t) ++ r
  left : x = value n (l ++ t)
  right : u = value n r

theorem Split.readout (h : Split n x u l t r) :
    x*u = space n r * a x + a u ∧ a u < space n r ∧
    decode (shape n t) (a x % space n t) = value n t ∧ value n t ∣ x := by
  obtain ⟨ho,hp,hc,hv,_⟩ := factor_data h.lower h.fixed (lt_shift n)
  rw [h.primes] at ho hp hc hv
  obtain ⟨hl,hr,_⟩ := List.pairwise_append.mp ho
  have ha : a x = code n (l++t) := by
    rw [h.left]
    exact prefix_code h.lower hl (fun p ht => hp p (List.mem_append_left _ ht))
  have hb : a u = code n r := by
    rw [h.right]
    exact prefix_code h.lower hr (fun p ht => hp p (List.mem_append_right _ ht))
  have he : x*u = n := by
    rw [h.left,h.right]
    simpa only [value,List.map_append,List.prod_append] using hv
  refine ⟨?_,hb ▸ small n r,?_,?_⟩
  · rw [he,ha,hb,mul_comm (space _ _),← code_append,hc]
  · rw [ha,code_append,add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (small _ _),read]
  · rw [h.left]
    simp only [value,List.map_append,List.prod_append]
    exact dvd_mul_left _ _

end DecimalFixedPoint.Batch.Decimal

