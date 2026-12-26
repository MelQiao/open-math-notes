import CycleTable

/-! # Excluding periods 1 through 29 by a complete divisor check -/

namespace DecimalFixedPoint.ShortCycle

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem no1 : excludes 1 :=
  exclude 1 [3, 3] (by decide +kernel)

theorem no2 : excludes 2 :=
  exclude 2 [3, 3, 11] (by decide +kernel)

theorem no3 : excludes 3 :=
  exclude 3 [3, 3, 3, 37] (by decide +kernel)

theorem no4 : excludes 4 :=
  exclude 4 [3, 3, 11, 101] (by decide +kernel)

theorem no5 : excludes 5 :=
  exclude 5 [3, 3, 41, 271] (by decide +kernel)

theorem no6 : excludes 6 :=
  exclude 6 [3, 3, 3, 7, 11, 13, 37] (by decide +kernel)

theorem no7 : excludes 7 :=
  exclude 7 [3, 3, 239, 4649] (by decide +kernel)

theorem no8 : excludes 8 :=
  exclude 8 [3, 3, 11, 73, 101, 137] (by decide +kernel)

theorem no9 : excludes 9 :=
  exclude 9 [3, 3, 3, 3, 37, 333667] (by decide +kernel)

theorem no10 : excludes 10 :=
  exclude 10 [3, 3, 11, 41, 271, 9091] (by decide +kernel)

theorem no11 : excludes 11 :=
  exclude 11 [3, 3, 21649, 513239] (by decide +kernel)

theorem no12 : excludes 12 :=
  exclude 12 [3, 3, 3, 7, 11, 13, 37, 101, 9901] (by decide +kernel)

theorem no13 : excludes 13 :=
  exclude 13 [3, 3, 53, 79, 265371653] (by decide +kernel)

theorem no14 : excludes 14 :=
  exclude 14 [3, 3, 11, 239, 4649, 909091] (by decide +kernel)

theorem no15 : excludes 15 :=
  exclude 15 [3, 3, 3, 31, 37, 41, 271, 2906161] (by decide +kernel)

theorem no16 : excludes 16 :=
  exclude 16 [3, 3, 11, 17, 73, 101, 137, 5882353] (by decide +kernel)

theorem no17 : excludes 17 :=
  exclude 17 [3, 3, 2071723, 5363222357] (by decide +kernel)

theorem no18 : excludes 18 :=
  exclude 18 [3, 3, 3, 3, 7, 11, 13, 19, 37, 52579, 333667] (by decide +kernel)

theorem no19 : excludes 19 :=
  exclude 19 [3, 3, 1111111111111111111] (by decide +kernel)

theorem no20 : excludes 20 :=
  exclude 20 [3, 3, 11, 41, 101, 271, 3541, 9091, 27961] (by decide +kernel)

theorem no21 : excludes 21 :=
  exclude 21 [3, 3, 3, 37, 43, 239, 1933, 4649, 10838689] (by decide +kernel)

theorem no22 : excludes 22 :=
  exclude 22 [3, 3, 11, 11, 23, 4093, 8779, 21649, 513239] (by decide +kernel)

theorem no23 : excludes 23 :=
  exclude 23 [3, 3, 11111111111111111111111] (by decide +kernel)

theorem no24 : excludes 24 :=
  exclude 24 [3, 3, 3, 7, 11, 13, 37, 73, 101, 137, 9901, 99990001] (by decide +kernel)

theorem no25 : excludes 25 :=
  exclude 25 [3, 3, 41, 271, 21401, 25601, 182521213001] (by decide +kernel)

theorem no26 : excludes 26 :=
  exclude 26 [3, 3, 11, 53, 79, 859, 265371653, 1058313049] (by decide +kernel)

theorem no27 : excludes 27 :=
  exclude 27 [3, 3, 3, 3, 3, 37, 757, 333667, 440334654777631] (by decide +kernel)

theorem no28 : excludes 28 :=
  exclude 28 [3, 3, 11, 29, 101, 239, 281, 4649, 909091, 121499449] (by decide +kernel)

theorem no29 : excludes 29 :=
  exclude 29 [3, 3, 3191, 16763, 43037, 62003, 77843839397] (by decide +kernel)

end DecimalFixedPoint.ShortCycle
