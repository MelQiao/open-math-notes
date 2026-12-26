import NormLift

/-! # Certificates for the remaining square classes -/

namespace DecimalFixedPoint.NormWheel

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def mods1 : List ℕ := [11]
def rows1 : List Row := step 1 2 mods1 initial

def mods2 : List ℕ := [13,7,37]
def rows2 : List Row := step 2 3 mods2 rows1

def mods3 : List ℕ := [9901,101]
def rows3 : List Row := step 6 2 mods3 rows2

def mods4 : List ℕ := [241,27961,2161,61,3541,211,31,271,41,9091]
def rows4 : List Row := step 12 5 mods4 rows3

def mods5 : List ℕ := [73,137]
def rows5 : List Row := step 60 2 mods5 rows4

def mods6 : List ℕ := [3169,29611,19,181]
def rows6 : List Row := step 120 3 mods6 rows5

def mods7 : List ℕ := [281,10837,631,43,2521,7841,239,29]
def rows7 : List Row := step 360 7 mods7 rows6

def mods8 : List ℕ := [337,3361,113,17,8929]
def rows8 : List Row := step 2520 2 mods8 rows7

def seeds : List Row :=
  [(1,1,0), (1,1,2), (1,3,0), (1,7,0), (1,9,0), (1,11,0),
   (1,11,1), (1,13,0), (1,17,0), (1,19,0), (1,21,0), (1,23,0),
   (1,27,0), (1,29,0), (1,31,0), (1,33,0), (1,37,0), (1,39,0),
   (1,41,0), (1,43,0), (1,47,0), (1,49,0), (1,51,0), (1,53,0),
   (1,57,0), (1,59,0), (1,61,0), (1,63,0), (1,67,0), (1,69,0),
   (1,71,0), (1,73,0), (1,73,3), (1,77,0), (1,79,0), (1,81,0),
   (1,83,0), (1,87,0), (1,89,0), (1,91,0), (1,93,0), (1,97,0),
   (1,99,0), (3,1,2), (3,1,1), (4,16,1), (4,24,4), (5,15,2),
   (7,1,2), (9,1,2), (10,10,1), (10,10,3), (11,1,2), (13,1,2),
   (17,1,2), (19,1,2), (21,1,2), (23,1,2), (27,1,2), (29,1,2),
   (31,1,2), (33,1,2), (37,1,2), (39,1,2), (41,1,2), (43,1,2),
   (47,1,2), (49,1,2), (51,1,2), (53,1,2), (57,1,2), (59,1,2),
   (61,1,2), (63,1,2), (67,1,2), (69,1,2), (71,1,2), (73,1,2),
   (77,1,2), (79,1,2), (81,1,2), (83,1,2), (87,1,2), (89,1,2),
   (91,1,2), (93,1,2), (97,1,2), (99,1,2)]

theorem known : rows8 = seeds := by decide +kernel

theorem start {b c n X : ℕ} (h : Matches b c n X)
    (h0 : (b,c,n%1) ∈ initial) : (b,c,n%5040) ∈ seeds := by
  have h1 := lift (H:=1) (f:=2) (ps:=mods1) (post:=rows1) h h0
    (by decide +kernel)
  have h2 := lift (H:=2) (f:=3) (ps:=mods2) (post:=rows2) h h1
    (by decide +kernel)
  have h3 := lift (H:=6) (f:=2) (ps:=mods3) (post:=rows3) h h2
    (by decide +kernel)
  have h4 := lift (H:=12) (f:=5) (ps:=mods4) (post:=rows4) h h3
    (by decide +kernel)
  have h5 := lift (H:=60) (f:=2) (ps:=mods5) (post:=rows5) h h4
    (by decide +kernel)
  have h6 := lift (H:=120) (f:=3) (ps:=mods6) (post:=rows6) h h5
    (by decide +kernel)
  have h7 := lift (H:=360) (f:=7) (ps:=mods7) (post:=rows7) h h6
    (by decide +kernel)
  have h8 := lift (H:=2520) (f:=2) (ps:=mods8) (post:=rows8) h h7
    (by decide +kernel)
  exact known ▸ h8

end DecimalFixedPoint.NormWheel
