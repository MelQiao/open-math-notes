import FermatChunks

/-! # Prefix 74, indices 670 through 704 -/

namespace DecimalFixedPoint.DecimalFermat

set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 180000

private def cases : List ℕ := [133466, 134461]

private theorem test133466 : ¬Nat.Prime ((740*10^133466+1)/2391) := by
  serialWitness 74 2391 133467

private theorem test134461 : ¬Nat.Prime ((740*10^134461+1)/2391) := by
  serialWitness 74 2391 134462

private theorem proved : Eliminated 740 2391 cases := by
  unfold cases
  apply add_case test133466
  apply add_case test134461
  exact done_list _ _

private def factors : List ℕ := [
  0, 12719022712049, 230419, 14237, 202357345723, 0, 6525295417, 169610724973201051,
  4414543, 430181, 61763, 10538537, 2143, 31, 7, 212941,
  13, 48650939, 873309491, 11027843, 7, 407479, 285813827, 73,
  17, 4853, 1109011026599, 37173488669, 403, 386474807, 78197117, 4891,
  7212331, 18325649, 13]

private theorem sieve : ∀ i : Fin 35, covered 740 2391 cases
    (136+199*(670+i.val)) (factors[i.val]?.getD 0) = true := by
  decide +kernel

theorem chainEnd74 {t : ℕ} (hl : 670 ≤ t) (ht : t < 705) :
    ¬Nat.Prime ((740*10^(136+199*t)+1)/2391) := by
  have hc := covered_sound (sieve ⟨t-670,by omega⟩) proved
  change ¬Nat.Prime ((740*10^(136+199*(670+(t-670)))+1)/2391) at hc
  rwa [Nat.add_sub_of_le hl] at hc

#print axioms chainEnd74

end DecimalFixedPoint.DecimalFermat
