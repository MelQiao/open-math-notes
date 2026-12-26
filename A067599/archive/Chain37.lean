import FermatChunks

/-! # Prefix 37, indices 123 through 142 -/

namespace DecimalFixedPoint.DecimalFermat

set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 180000

private def cases : List ℕ := [115056, 116916, 126216]

private theorem test115056 : ¬Nat.Prime ((370*10^115056+1)/2177) := by
  serialWitness 37 2177 115057

private theorem test116916 : ¬Nat.Prime ((370*10^116916+1)/2177) := by
  serialWitness 37 2177 116917

private theorem test126216 : ¬Nat.Prime ((370*10^126216+1)/2177) := by
  serialWitness 37 2177 126217

private theorem proved : Eliminated 370 2177 cases := by
  unfold cases
  apply add_case test115056
  apply add_case test116916
  apply add_case test126216
  exact done_list _ _

private def factors : List ℕ := [
  0, 1491513121, 0, 2453509, 12127377875777, 3989243, 17, 124242659,
  9001472862823, 66879511, 382693309, 97, 0, 2436619, 98209, 2620037,
  1953290040205829218627, 5742153478422661, 74796035917, 963818347]

private theorem sieve : ∀ i : Fin 20, covered 370 2177 cases
    (666+930*(123+i.val)) (factors[i.val]?.getD 0) = true := by
  decide +kernel

theorem chain37 {t : ℕ} (hl : 123 ≤ t) (ht : t < 143) :
    ¬Nat.Prime ((370*10^(666+930*t)+1)/2177) := by
  have hc := covered_sound (sieve ⟨t-123,by omega⟩) proved
  change ¬Nat.Prime ((370*10^(666+930*(123+(t-123)))+1)/2177) at hc
  rwa [Nat.add_sub_of_le hl] at hc

#print axioms chain37

end DecimalFixedPoint.DecimalFermat
