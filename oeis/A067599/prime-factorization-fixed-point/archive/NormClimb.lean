import NormSeed

/-! # Certificates for the remaining square classes -/

namespace DecimalFixedPoint.NormWheel

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem valid9 : check 5040 11 [2311,617,991,3851,67,331,6469] seeds seeds = true := by
  decide +kernel

theorem valid10 : check 55440 13 [24571,1171,79,19501,2003,15601,157] seeds seeds = true := by
  decide +kernel

theorem valid11 : check 720720 17 [6733,1021,4999,3571,1123,2143,103,1871] seeds seeds = true := by
  decide +kernel

theorem valid12 : check 12252240 19 [21319,419,761,20749,17291,2927,6917,647] seeds seeds = true := by
  decide +kernel

theorem valid13 : check 232792560 23 [2347,3221,36433,31511,15641,16561,23599,139] seeds seeds = true := by
  decide +kernel

theorem valid14 : check 5354228880 29 [29581,28711,23143,4177,22679,26449,18097,233] seeds seeds = true := by
  decide +kernel

theorem valid15 : check 155272637520 31 [18539,2729,21391,12277,17981,4217,12959,1489] seeds seeds = true := by
  decide +kernel

theorem valid16 : check 4813451763120 37 [13469,14431,12211,26641,12433,30637,223,11471,1259] seeds seeds = true := by
  decide +kernel

theorem valid17 : check 178097715235440 41 [2543,19681,6971,10169,9349,1231,23371,2953,1723] seeds seeds = true := by
  decide +kernel

theorem valid18 : check 7302006324653040 43 [22877,4817,20641,14621,3527,22447,29671,31649,1291] seeds seeds = true := by
  decide +kernel

theorem valid19 : check 313986271960080720 47 [5641,20399,23971,39293,659,6299,10529,2069,1129] seeds seeds = true := by
  decide +kernel

theorem valid20 : check 14757354782123793840 53 [24169,9859,31907,33073,6361,11131,4241,33391,2969] seeds seeds = true := by
  decide +kernel

theorem valid21 : check 782139803452561073520 59 [23011,709,37997,3187,20297,1063,827,10739,2833] seeds seeds = true := by
  decide +kernel


end DecimalFixedPoint.NormWheel
