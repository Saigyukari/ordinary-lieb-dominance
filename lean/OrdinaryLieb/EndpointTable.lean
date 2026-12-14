module
public import OrdinaryLieb.InitialWidth

/-! Cases in which the uncorrected reference value already dominates the alternating value. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d w : ℕ} {x t y : ℚ}


namespace Checks

theorem base2 : Uniform 2 0 := by
  rw [← Rat.cast_zero (α:=ℝ)]
  refine endpoint_uniform (q:=2) ?_ ?_ ?_ (endpoint ?_) <;> decide +kernel

theorem base3 : Uniform 3 1 := by
  rw [← Rat.cast_one (α:=ℝ)]
  refine endpoint_uniform (q:=2) ?_ ?_ ?_ (endpoint ?_) <;> decide +kernel

theorem base4 : Uniform 4 2 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 2]
  refine endpoint_uniform (q:=4) ?_ ?_ ?_ (endpoint ?_) <;> decide +kernel

theorem base5 : Uniform 5 3 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 3]
  refine endpoint_uniform (q:=4) ?_ ?_ ?_ (endpoint ?_) <;> decide +kernel

theorem base6 : Uniform 6 4 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 4]
  refine endpoint_uniform (q:=6) ?_ ?_ ?_ (endpoint ?_) <;> decide +kernel

theorem base7 : Uniform 7 5 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 5]
  refine endpoint_uniform (q:=6) ?_ ?_ ?_ (endpoint ?_) <;> decide +kernel

theorem base9 : Uniform 9 7 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 7]
  refine endpoint_uniform (q:=8) ?_ ?_ ?_ (endpoint ?_) <;> decide +kernel

theorem oddFrom12 (hn : 19 ≤ n) (he : Even (n-1)) : Uniform n 10 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 10]
  refine last_odd ?_ ?_ ?_ ?_ hn he <;> decide +kernel

theorem oddFrom13 (hn : 23 ≤ n) (he : Even (n-1)) : Uniform n 11 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 11]
  refine last_odd ?_ ?_ ?_ ?_ hn he <;> decide +kernel

theorem oddFrom14 (hn : 27 ≤ n) (he : Even (n-1)) : Uniform n 12 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 12]
  refine last_odd ?_ ?_ ?_ ?_ hn he <;> decide +kernel

theorem oddFrom15 (hn : 31 ≤ n) (he : Even (n-1)) : Uniform n 13 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 13]
  refine last_odd ?_ ?_ ?_ ?_ hn he <;> decide +kernel

theorem oddFrom16 (hn : 35 ≤ n) (he : Even (n-1)) : Uniform n 14 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 14]
  refine last_odd ?_ ?_ ?_ ?_ hn he <;> decide +kernel

theorem oddFrom17 (hn : 39 ≤ n) (he : Even (n-1)) : Uniform n 15 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 15]
  refine last_odd ?_ ?_ ?_ ?_ hn he <;> decide +kernel

end Checks

end OrdinaryLieb.Spectral
