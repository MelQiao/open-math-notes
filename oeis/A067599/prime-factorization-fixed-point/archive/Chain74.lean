import FermatChunks

/-! # Prefix 74, indices 513 through 577 -/

namespace DecimalFixedPoint.DecimalFermat

set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 180000

private def cases : List ℕ := [102223, 106601, 107397, 111775, 114362]

private theorem test102223 : ¬Nat.Prime ((740*10^102223+1)/2391) := by
  serialWitness 74 2391 102224

private theorem test106601 : ¬Nat.Prime ((740*10^106601+1)/2391) := by
  serialWitness 74 2391 106602

private theorem test107397 : ¬Nat.Prime ((740*10^107397+1)/2391) := by
  serialWitness 74 2391 107398

private theorem test111775 : ¬Nat.Prime ((740*10^111775+1)/2391) := by
  serialWitness 74 2391 111776

private theorem test114362 : ¬Nat.Prime ((740*10^114362+1)/2391) := by
  serialWitness 74 2391 114363

private theorem proved : Eliminated 740 2391 cases := by
  unfold cases
  apply add_case test102223
  apply add_case test106601
  apply add_case test107397
  apply add_case test111775
  apply add_case test114362
  exact done_list _ _

private def factors : List ℕ := [
  0, 941, 211, 294119, 18266177311, 6035731, 23, 6672307193,
  327797, 44191, 86113122899, 102791, 73, 7687, 2096387, 7,
  39262138379, 1067287247, 19406969, 11214980431, 4301963, 119, 0, 1292422634087,
  232187, 58478747, 0, 7, 1894283059, 233467, 1901642179, 7364480664050117,
  3715499, 7, 199, 12993929, 73, 2412181, 6409745083505923, 2317,
  463, 13, 1674133, 899387, 73, 7, 2914344885527, 13,
  0, 6992327, 338978304324167, 7, 39369432269041801, 4186403, 13781, 4919,
  67, 2499287, 937, 39565260631, 986777168388083, 0, 73849367, 7,
  2755532853737533]

private theorem sieve : ∀ i : Fin 65, covered 740 2391 cases
    (136+199*(513+i.val)) (factors[i.val]?.getD 0) = true := by
  decide +kernel

theorem chain74 {t : ℕ} (hl : 513 ≤ t) (ht : t < 578) :
    ¬Nat.Prime ((740*10^(136+199*t)+1)/2391) := by
  have hc := covered_sound (sieve ⟨t-513,by omega⟩) proved
  change ¬Nat.Prime ((740*10^(136+199*(513+(t-513)))+1)/2391) at hc
  rwa [Nat.add_sub_of_le hl] at hc

#print axioms chain74

end DecimalFixedPoint.DecimalFermat
