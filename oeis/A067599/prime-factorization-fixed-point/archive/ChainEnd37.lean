import FermatChunks

/-! # Prefix 37, indices 143 through 150 -/

namespace DecimalFixedPoint.DecimalFermat

set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 180000

private def cases : List ℕ := [133656, 138306]

private theorem test133656 : ¬Nat.Prime ((370*10^133656+1)/2177) := by
  serialWitness 37 2177 133657

private theorem test138306 : ¬Nat.Prime ((370*10^138306+1)/2177) := by
  serialWitness 37 2177 138307

private theorem proved : Eliminated 370 2177 cases := by
  unfold cases
  apply add_case test133656
  apply add_case test138306
  exact done_list _ _

private def factors : List ℕ := [
  0, 380333, 119, 113799409, 29, 0, 12750247, 24572761583]

private theorem sieve : ∀ i : Fin 8, covered 370 2177 cases
    (666+930*(143+i.val)) (factors[i.val]?.getD 0) = true := by
  decide +kernel

theorem chainEnd37 {t : ℕ} (hl : 143 ≤ t) (ht : t < 151) :
    ¬Nat.Prime ((370*10^(666+930*t)+1)/2177) := by
  have hc := covered_sound (sieve ⟨t-143,by omega⟩) proved
  change ¬Nat.Prime ((370*10^(666+930*(143+(t-143)))+1)/2177) at hc
  rwa [Nat.add_sub_of_le hl] at hc

#print axioms chainEnd37

end DecimalFixedPoint.DecimalFermat
