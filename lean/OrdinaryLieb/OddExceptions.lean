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

theorem odd11at11 : Uniform 11 9 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 9]
  refine residual (q:=10) (w:=3) (t:=3/4) (y:=1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

theorem odd12at13 : Uniform 13 10 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 10]
  refine residual (q:=12) (w:=4) (t:=3/4) (y:=3/2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

theorem odd12at15 : Uniform 15 10 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 10]
  refine residual (q:=14) (w:=4) (t:=3/4) (y:=3/2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

theorem odd12at17 : Uniform 17 10 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 10]
  refine residual (q:=16) (w:=4) (t:=3/4) (y:=3/2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

theorem odd13at17 : Uniform 17 11 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 11]
  refine residual (q:=16) (w:=5) (t:=3/4) (y:=5/2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

theorem odd13at19 : Uniform 19 11 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 11]
  refine residual (q:=18) (w:=5) (t:=3/4) (y:=5/2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

theorem odd13at21 : Uniform 21 11 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 11]
  refine residual (q:=20) (w:=5) (t:=3/4) (y:=5/2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

theorem odd14at21 : Uniform 21 12 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 12]
  refine residual (q:=20) (w:=6) (t:=3/4) (y:=4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

theorem odd14at23 : Uniform 23 12 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 12]
  refine residual (q:=22) (w:=6) (t:=3/4) (y:=4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

theorem odd14at25 : Uniform 25 12 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 12]
  refine residual (q:=24) (w:=6) (t:=3/4) (y:=4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

end Checks

end OrdinaryLieb.Spectral
