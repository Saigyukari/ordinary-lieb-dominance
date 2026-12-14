module
public import OrdinaryLieb.MarginExpansion

/-! Rational coefficient bounds for group 3 of the entropy expansion. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {b q l d i j : ℕ} {x y z v u s t r : ℝ}

open Real
open Energy (ent)
def part3 (x r _z : ℝ) :=
  3.236066*x^2 - 1.93649364*x + 0.184049*r^2 + 0.1746442*r + 4.8270008389

set_option maxHeartbeats 1200000 in
theorem part3_le (h₁ : 0 ≤ x) (h₂ : x ≤ 0.04) (h₃ : 0.32 ≤ r) (h₄ : r ≤ 0.375)
    (_h₅ : 0 ≤ z) (_h₆ : z ≤ 0.37) :
    part3 x r z ≤
      2*ent (0.37) + 2*ent (1-x) + ent (3.37)
     + ent (1+x) + ent (0.5+r/2) + ent (2+x)
     + ent (1.37-2*x) := by
  have atom14 := ent_lo (x:=0.37) (p:=0.37) (y:=0.37) (a:=-0.994258) (k:=1.351351)
    (by norm_num) (by linarith) (by linarith)
    (by norm_num [LogBound.low,LogBound.up,LogBound.P,LogBound.Q]) (by norm_num)
  have atom15 := ent_lo (x:=0.98) (p:=1) (y:=1-x) (a:=-0.020203) (k:=0.506756)
    (by norm_num) (by linarith) (by linarith)
    (by norm_num [LogBound.low,LogBound.up,LogBound.P,LogBound.Q]) (by norm_num)
  have atom16 := ent_lo (x:=3.37) (p:=3.37) (y:=3.37) (a:=1.214881) (k:=0.148367)
    (by norm_num) (by linarith) (by linarith)
    (by norm_num [LogBound.low,LogBound.up,LogBound.P,LogBound.Q]) (by norm_num)
  have atom17 := ent_lo (x:=1.02) (p:=1.04) (y:=1+x) (a:=0.019802) (k:=0.487012)
    (by norm_num) (by linarith) (by linarith)
    (by norm_num [LogBound.low,LogBound.up,LogBound.P,LogBound.Q]) (by norm_num)
  have atom18 := ent_lo (x:=0.675) (p:=0.6875) (y:=0.5+r/2) (a:=-0.393043) (k:=0.736196)
    (by norm_num) (by linarith) (by linarith)
    (by norm_num [LogBound.low,LogBound.up,LogBound.P,LogBound.Q]) (by norm_num)
  have atom19 := ent_lo (x:=2.02) (p:=2.04) (y:=2+x) (a:=0.703097) (k:=0.24671)
    (by norm_num) (by linarith) (by linarith)
    (by norm_num [LogBound.low,LogBound.up,LogBound.P,LogBound.Q]) (by norm_num)
  have atom20 := ent_lo (x:=1.33) (p:=1.37) (y:=1.37-2*x) (a:=0.285178) (k:=0.372208)
    (by norm_num) (by linarith) (by linarith)
    (by norm_num [LogBound.low,LogBound.up,LogBound.P,LogBound.Q]) (by norm_num)
  unfold part3
  linarith only [atom14,atom15,atom16,atom17,atom18,atom19,atom20]

end OrdinaryLieb.Spectral
