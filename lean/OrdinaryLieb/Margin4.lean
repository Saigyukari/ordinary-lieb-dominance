module
public import OrdinaryLieb.MarginExpansion

/-! Rational coefficient bounds for group 4 of the entropy expansion. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {b q l d i j : ℕ} {x y z v u s t r : ℝ}

open Real
open Energy (ent)
def part4 (x r z : ℝ) :=
  2.629693*x^2 + 1.912352*x*r - 2.041968*x*z - 7.37419012*x + 1.54280375*r^2 + 1.827869*r*z - 6.073543065*r + 1.936999*z^2 - 2.44044259*z + 6.997633949575

set_option maxHeartbeats 1200000 in
theorem part4_le (h₁ : 0 ≤ x) (h₂ : x ≤ 0.04) (h₃ : 0.32 ≤ r) (h₄ : r ≤ 0.375)
    (h₅ : 0 ≤ z) (h₆ : z ≤ 0.37) :
    part4 x r z ≤
      ent (r+z) + ent (1+x-z) + ent (2-x-r)
     + ent (1.87-x-r/2) + ent (1.5-2*x-r/2+z) + ent (3.37-x-r-z) := by
  have atom21 := ent_lo (x:=0.45) (p:=0.745) (y:=r+z) (a:=-0.798509) (k:=0.911854)
    (by norm_num) (by linarith) (by linarith)
    (by norm_num [LogBound.low,LogBound.up,LogBound.P,LogBound.Q]) (by norm_num)
  have atom22 := ent_lo (x:=0.92) (p:=1.04) (y:=1+x-z) (a:=-0.083382) (k:=0.520833)
    (by norm_num) (by linarith) (by linarith)
    (by norm_num [LogBound.low,LogBound.up,LogBound.P,LogBound.Q]) (by norm_num)
  have atom23 := ent_lo (x:=1.63) (p:=1.68) (y:=2-x-r) (a:=0.48858) (k:=0.303643)
    (by norm_num) (by linarith) (by linarith)
    (by norm_num [LogBound.low,LogBound.up,LogBound.P,LogBound.Q]) (by norm_num)
  have atom24 := ent_lo (x:=1.675) (p:=1.71) (y:=1.87-x-r/2) (a:=0.515813) (k:=0.296442)
    (by norm_num) (by linarith) (by linarith)
    (by norm_num [LogBound.low,LogBound.up,LogBound.P,LogBound.Q]) (by norm_num)
  have atom25 := ent_lo (x:=1.385) (p:=1.71) (y:=1.5-2*x-r/2+z) (a:=0.3257) (k:=0.334821)
    (by norm_num) (by linarith) (by linarith)
    (by norm_num [LogBound.low,LogBound.up,LogBound.P,LogBound.Q]) (by norm_num)
  have atom26 := ent_lo (x:=2.9) (p:=3.05) (y:=3.37-x-r-z) (a:=1.064701) (k:=0.169491)
    (by norm_num) (by linarith) (by linarith)
    (by norm_num [LogBound.low,LogBound.up,LogBound.P,LogBound.Q]) (by norm_num)
  unfold part4
  linarith only [atom21,atom22,atom23,atom24,atom25,atom26]

end OrdinaryLieb.Spectral
