module
public import OrdinaryLieb.InitialWidth

/-! Scalar estimates at the initial widths. Distances are specified by their least value and count. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d w : ℕ} {x t y : ℚ}


namespace Checks

set_option maxHeartbeats 1500000

theorem odd18 (hn : 37 ≤ n) (he : Even (n-1)) : Uniform n 16 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 16]
  refine onward (b:=37) (d:=1) (i:=18) (w:=9) (x:=16) (t:=89/100)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hn he <;> decide +kernel

theorem odd19 (hn : 39 ≤ n) (he : Even (n-1)) : Uniform n 17 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 17]
  refine onward (b:=39) (d:=1) (i:=19) (w:=9) (x:=17) (t:=89/100)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hn he <;> decide +kernel

theorem odd20 (hn : 41 ≤ n) (he : Even (n-1)) : Uniform n 18 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 18]
  refine onward (b:=41) (d:=1) (i:=20) (w:=9) (x:=18) (t:=89/100)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hn he <;> decide +kernel

theorem odd21 (hn : 43 ≤ n) (he : Even (n-1)) : Uniform n 19 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 19]
  refine onward (b:=43) (d:=1) (i:=21) (w:=9) (x:=19) (t:=89/100)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hn he <;> decide +kernel

theorem odd22 (hn : 47 ≤ n) (he : Even (n-1)) : Uniform n 20 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 20]
  refine onward (b:=47) (d:=1) (i:=24) (w:=9) (x:=20) (t:=89/100)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hn he <;> decide +kernel

theorem odd23 (hn : 51 ≤ n) (he : Even (n-1)) : Uniform n 21 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 21]
  refine onward (b:=51) (d:=1) (i:=27) (w:=9) (x:=21) (t:=89/100)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hn he <;> decide +kernel

theorem odd24 (hn : 55 ≤ n) (he : Even (n-1)) : Uniform n 22 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 22]
  refine onward (b:=55) (d:=1) (i:=30) (w:=9) (x:=22) (t:=89/100)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hn he <;> decide +kernel

end Checks

end OrdinaryLieb.Spectral
