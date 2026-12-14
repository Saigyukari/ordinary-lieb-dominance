module
public import OrdinaryLieb.MarginExpansion

/-! Rational coefficient bounds for group 2 of the entropy expansion. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {b q l d i j : ℕ} {x y z v u s t r : ℝ}

open Real
open Energy (ent)
def part2 (x r z : ℝ) :=
  -2.717561*x^2 - 1.655936*x*r - 0.252292*x*z + 8.01666424*x - 0.59890675*r^2 - 0.71008*r*z + 4.799156445*r - 0.583934*z^2 + 3.62418164*z - 12.345807047275

set_option maxHeartbeats 1200000 in
theorem part2_le (h₁ : 0 ≤ x) (h₂ : x ≤ 0.04) (_h₃ : 0.32 ≤ r) (h₄ : r ≤ 0.375)
    (_h₅ : 0 ≤ z) (h₆ : z ≤ 0.37) :
    part2 x r z ≤
      - ent (1.87-2*x-r/2) - ent (2.37+x-z) - ent (3.37-x-r)
     - ent (2-x-r-z) - 2*ent (2) - 2*ent (1.37-x) := by
  have atom8 := ent_hi (x:=1.655) (p:=1.6025) (y:=1.87-2*x-r/2) (a:=0.503802) (k:=0.305415)
    (by norm_num) (by norm_num) (by linarith)
    (by norm_num [LogBound.up,LogBound.P,LogBound.Q]) (by norm_num)
  have atom9 := ent_hi (x:=2.29) (p:=2) (y:=2.37+x-z) (a:=0.828553) (k:=0.228894)
    (by norm_num) (by norm_num) (by linarith)
    (by norm_num [LogBound.up,LogBound.P,LogBound.Q]) (by norm_num)
  have atom10 := ent_hi (x:=3) (p:=2.955) (y:=3.37-x-r) (a:=1.098626) (k:=0.167513)
    (by norm_num) (by norm_num) (by linarith)
    (by norm_num [LogBound.up,LogBound.P,LogBound.Q]) (by norm_num)
  have atom11 := ent_hi (x:=1.53) (p:=1.215) (y:=2-x-r-z) (a:=0.425268) (k:=0.35504)
    (by norm_num) (by norm_num) (by linarith)
    (by norm_num [LogBound.up,LogBound.P,LogBound.Q]) (by norm_num)
  have atom12 := ent_hi (x:=2) (p:=2) (y:=2) (a:=0.693148) (k:=0.25)
    (by norm_num) (by norm_num) (by linarith)
    (by norm_num [LogBound.up,LogBound.P,LogBound.Q]) (by norm_num)
  have atom13 := ent_hi (x:=1.35) (p:=1.33) (y:=1.37-x) (a:=0.300105) (k:=0.372227)
    (by norm_num) (by norm_num) (by linarith)
    (by norm_num [LogBound.up,LogBound.P,LogBound.Q]) (by norm_num)
  unfold part2
  linarith only [atom8,atom9,atom10,atom11,atom12,atom13]

end OrdinaryLieb.Spectral
