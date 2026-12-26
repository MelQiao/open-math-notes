import CycleLow
import CycleMiddle
import CycleLarge
import CycleHigh

/-! # The step in a nonempty prefix progression has at least 60 digits of separation -/

namespace DecimalFixedPoint.Progression

open ShortCycle OeisA67599

private theorem checked {h : ℕ} (hh : 0<h) (ht : h<60) : excludes h := by
  interval_cases h
  · exact no1
  · exact no2
  · exact no3
  · exact no4
  · exact no5
  · exact no6
  · exact no7
  · exact no8
  · exact no9
  · exact no10
  · exact no11
  · exact no12
  · exact no13
  · exact no14
  · exact no15
  · exact no16
  · exact no17
  · exact no18
  · exact no19
  · exact no20
  · exact no21
  · exact no22
  · exact no23
  · exact no24
  · exact no25
  · exact no26
  · exact no27
  · exact no28
  · exact no29
  · exact no30
  · exact no31
  · exact no32
  · exact no33
  · exact no34
  · exact no35
  · exact no36
  · exact no37
  · exact no38
  · exact no39
  · exact no40
  · exact no41
  · exact no42
  · exact no43
  · exact no44
  · exact no45
  · exact no46
  · exact no47
  · exact no48
  · exact no49
  · exact no50
  · exact no51
  · exact no52
  · exact no53
  · exact no54
  · exact no55
  · exact no56
  · exact no57
  · exact no58
  · exact no59

theorem period_sixty {m d : ℕ} (hd : fits m d) (hl : 10*a m < m-10)
    (hu : m-10 ≤ 100*a m) : 60 ≤ period m := by
  by_contra! h
  have hh := (period_bounds hd).1
  have ht := match_period hd hl hu hh h (dvd_refl _)
  have hx := checked hh h _ (order_iff.mp (dvd_refl _))
  exact Bool.false_ne_true (hx.symm.trans ht)

end DecimalFixedPoint.Progression
