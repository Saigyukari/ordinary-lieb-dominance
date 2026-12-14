module
public import OrdinaryLieb.EntropyQuadratic

/-! Cancel the apparent singular term at zero missing fraction before taking tangents. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {b q l d i j : ℕ} {x y z v u s t r : ℝ}

open Real
open Energy (ent)
def collected (x r z : ℝ) :=
    - ent (r) - ent (1-r) - ent (1+2*x)
     - ent (0.37+r) - ent (1-2*x+z) - ent (0.5+r/2+z)
     - ent (1.5-x-r/2) - ent (1.87-2*x-r/2) - ent (2.37+x-z)
     - ent (3.37-x-r) - ent (2-x-r-z) - 2*ent (2)
     - 2*ent (1.37-x) + 2*ent (0.37) + 2*ent (1-x)
     + ent (3.37) + ent (1+x) + ent (0.5+r/2)
     + ent (2+x) + ent (1.37-2*x) + ent (r+z)
     + ent (1+x-z) + ent (2-x-r) + ent (1.87-x-r/2)
     + ent (1.5-2*x-r/2+z) + ent (3.37-x-r-z)
theorem margin_eq (x r z : ℝ) : margin x r z = collected x r z := by
  unfold margin hRate gainRate markRate vRate entropy costRate arc inc prim start collected
  ring_nf

end OrdinaryLieb.Spectral
