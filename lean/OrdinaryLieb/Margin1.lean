module
public import OrdinaryLieb.MarginExpansion

/-! Rational coefficient bounds for group 1 of the entropy expansion. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {b q l d i j : ℕ} {x y z v u s t r : ℝ}

open Real
open Energy (ent)
def part1 (x r z : ℝ) :=
  -4.317624*x^2 - 0.386404*x*r + 1.9825*x*z + 1.41399636*x - 3.22447125*r^2 - 0.682633*r*z + 2.541205255*r - 1.178258*z^2 - 1.36845385*z + 0.281839139275

set_option maxHeartbeats 1200000 in
theorem part1_le (h₁ : 0 ≤ x) (h₂ : x ≤ 0.04) (h₃ : 0.32 ≤ r) (h₄ : r ≤ 0.375)
    (h₅ : 0 ≤ z) (_h₆ : z ≤ 0.37) :
    part1 x r z ≤
      - ent (r) - ent (1-r) - ent (1+2*x)
     - ent (0.37+r) - ent (1-2*x+z) - ent (0.5+r/2+z)
     - ent (1.5-x-r/2) := by
  have atom1 := ent_hi (x:=0.35) (p:=0.32) (y:=r) (a:=-1.049814) (k:=1.473215)
    (by norm_num) (by norm_num) (by linarith)
    (by norm_num [LogBound.up,LogBound.P,LogBound.Q]) (by norm_num)
  have atom2 := ent_hi (x:=0.65) (p:=0.625) (y:=1-r) (a:=-0.430782) (k:=0.779488)
    (by norm_num) (by norm_num) (by linarith)
    (by norm_num [LogBound.up,LogBound.P,LogBound.Q]) (by norm_num)
  have atom3 := ent_hi (x:=1.04) (p:=1) (y:=1+2*x) (a:=0.039221) (k:=0.48718)
    (by norm_num) (by norm_num) (by linarith)
    (by norm_num [LogBound.up,LogBound.P,LogBound.Q]) (by norm_num)
  have atom4 := ent_hi (x:=0.72) (p:=0.69) (y:=0.37+r) (a:=-0.328504) (k:=0.704509)
    (by norm_num) (by norm_num) (by linarith)
    (by norm_num [LogBound.up,LogBound.P,LogBound.Q]) (by norm_num)
  have atom5 := ent_hi (x:=1.06) (p:=0.92) (y:=1-2*x+z) (a:=0.058269) (k:=0.495625)
    (by norm_num) (by norm_num) (by linarith)
    (by norm_num [LogBound.up,LogBound.P,LogBound.Q]) (by norm_num)
  have atom6 := ent_hi (x:=0.775) (p:=0.66) (y:=0.5+r/2+z) (a:=-0.254892) (k:=0.682633)
    (by norm_num) (by norm_num) (by linarith)
    (by norm_num [LogBound.up,LogBound.P,LogBound.Q]) (by norm_num)
  have atom7 := ent_hi (x:=1.305) (p:=1.2725) (y:=1.5-x-r/2) (a:=0.266204) (k:=0.386404)
    (by norm_num) (by norm_num) (by linarith)
    (by norm_num [LogBound.up,LogBound.P,LogBound.Q]) (by norm_num)
  unfold part1
  linarith only [atom1,atom2,atom3,atom4,atom5,atom6,atom7]

end OrdinaryLieb.Spectral
