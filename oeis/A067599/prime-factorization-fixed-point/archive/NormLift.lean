import NormWheel

/-! # Keep only the possible residue classes of the exponent -/

namespace DecimalFixedPoint.NormWheel

abbrev Row := ℕ × ℕ × ℕ

def initial : List Row :=
  (List.range 100).flatMap fun i =>
    ((List.range (100/(i+1))).filter fun j =>
      decide ((i+1).gcd 100 = (j+1).gcd 100)).map fun j => (i+1,j+1,0)

def step (H f : ℕ) (ps : List ℕ) (rows : List Row) : List Row :=
  rows.flatMap fun x =>
    let b := x.1
    let c := x.2.1
    let r := x.2.2
    ((List.range f).filter fun d => ps.all (possible b c (r+H*d))).map
      fun d => (b,c,r+H*d)

def check (H f : ℕ) (ps : List ℕ) (pre post : List Row) : Bool :=
  decide (0 < H ∧ 0 < f) && ps.all (valid (H*f)) && (step H f ps pre == post)

variable {H f b c n X : ℕ} {ps : List ℕ} {pre post : List Row}

theorem begin_lift (hb : 0 < b) (hc : 0 < c) (h : b*c ≤ 100) (hg : b.gcd 100=c.gcd 100) :
    (b,c,n%1) ∈ initial := by
  have h₁ := (Nat.le_mul_of_pos_right b hc).trans h
  have h₂ : c ≤ 100/b := (Nat.le_div_iff_mul_le hb).mpr (by rw [mul_comm]; exact h)
  refine List.mem_flatMap.mpr ⟨b-1,List.mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel hb]
  refine List.mem_map.mpr ⟨c-1,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,?_⟩
  · simpa only [decide_eq_true_eq,Nat.sub_add_cancel hc] using hg
  simp only [Nat.sub_add_cancel hc,show n%1=0 by omega]

theorem lift (h : Matches b c n X) (hs : (b,c,n%H) ∈ pre)
    (ht : check H f ps pre post = true) :
    (b,c,n%(H*f)) ∈ post := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ht
  obtain ⟨⟨⟨hH,hf⟩,hp⟩,rfl⟩ := ht
  have he : n%H + H*(n/H%f) = n%(H*f) := by
    simpa only [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] using
      Nat.mod_add_div (n%(H*f)) H
  refine List.mem_flatMap.mpr ⟨(b,c,n%H),hs,?_⟩
  refine List.mem_map.mpr ⟨n/H%f,List.mem_filter.mpr
    ⟨List.mem_range.mpr (Nat.mod_lt _ hf),?_⟩,?_⟩
  · exact List.all_eq_true.mpr (fun p hmem =>
      possible_of_square h (Nat.mul_pos hH hf) (List.all_eq_true.mp hp p hmem) he.symm)
  exact congrArg (fun r => (b,c,r)) he

end DecimalFixedPoint.NormWheel
