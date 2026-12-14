module
public import OrdinaryLieb.OddArithmetic

/-! The exceptional odd widths. At each height use the same marks and the same point of tangency. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d w : ℕ} {x t y : ℚ}


namespace Checks

set_option maxHeartbeats 2000000

theorem odd15at25 : Uniform 25 13 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 13]
  refine residual (q:=24) (w:=7) (t:=3/4) (y:=11/2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

theorem odd15at27 : Uniform 27 13 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 13]
  refine residual (q:=26) (w:=7) (t:=3/4) (y:=11/2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

theorem odd15at29 : Uniform 29 13 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 13]
  refine residual (q:=28) (w:=7) (t:=3/4) (y:=11/2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

theorem odd16at29 : Uniform 29 14 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 14]
  refine residual (q:=28) (w:=8) (t:=3/4) (y:=7) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

theorem odd16at31 : Uniform 31 14 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 14]
  refine residual (q:=30) (w:=8) (t:=3/4) (y:=7) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

theorem odd16at33 : Uniform 33 14 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 14]
  refine residual (q:=32) (w:=8) (t:=3/4) (y:=7) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

theorem odd17at33 : Uniform 33 15 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 15]
  refine residual (q:=32) (w:=9) (t:=3/4) (y:=9) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

theorem odd17at35 : Uniform 35 15 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 15]
  refine residual (q:=34) (w:=9) (t:=3/4) (y:=9) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

theorem odd17at37 : Uniform 37 15 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 15]
  refine residual (q:=36) (w:=9) (t:=3/4) (y:=9) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

end Checks

end OrdinaryLieb.Spectral
