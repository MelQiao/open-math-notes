import ClearWord
import CycleSixty

/-! # Small periods cannot produce such long central repetitions -/

namespace DecimalFixedPoint.Clear

open OeisA67599 Progression DecimalFixedPoint.Affine

theorem sixty {n f t P W S l H : ℕ} (hn : 2 ≤ n) (ha : a n = n) (hf : 0 < f)
    (hp : P < 10^H) (hw : W < 10^f) (hpw : 0 < P+W)
    (hl : l ≤ H) (hs : S < 10^l) (he : n = copies P W f t*10^l+S)
    (hd : threshold (few n 2) (f+H) ≤ f*t+l) : 60 ≤ f := by
  obtain ⟨_,m,q,rfl,hm,hq,hmax,_,hf',_⟩ := word hn ha hf hp hw hpw hl hs he hd
  have eq := (last_prime_iff hm hq hmax).mp ha
  have ht : fits m (Nat.digits 10 q).length := ⟨q,eq.symm⟩
  obtain ⟨h₁,h₂⟩ := prefix_range hq eq
  exact (period_sixty ht (by omega) (by omega)).trans (Nat.le_of_dvd hf hf')

end DecimalFixedPoint.Clear

