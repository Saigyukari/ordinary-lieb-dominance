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

theorem even8at8 : Uniform 8 6 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 6]
  refine initial (b:=8) (d:=0) (i:=4) (w:=3) (x:=6) (t:=2/3)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

theorem even10at10 : Uniform 10 8 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 8]
  refine initial (b:=10) (d:=0) (i:=4) (w:=6) (x:=8) (t:=2/3)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

theorem even12at16 : Uniform 16 10 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 10]
  refine initial (b:=16) (d:=0) (i:=9) (w:=4) (x:=10) (t:=2/3)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

theorem even12 (hn : 18 ≤ n) (he : Even n) : Uniform n 10 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 10]
  refine onward (b:=18) (d:=0) (i:=10) (w:=3) (x:=10) (t:=2/3)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hn he <;> decide +kernel

theorem even13at18 : Uniform 18 11 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 11]
  refine initial (b:=18) (d:=0) (i:=8) (w:=6) (x:=11) (t:=3/5)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

theorem even13 (hn : 20 ≤ n) (he : Even n) : Uniform n 11 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 11]
  refine onward (b:=20) (d:=0) (i:=11) (w:=4) (x:=11) (t:=3/5)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hn he <;> decide +kernel

theorem even14 (hn : 22 ≤ n) (he : Even n) : Uniform n 12 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 12]
  refine onward (b:=22) (d:=0) (i:=13) (w:=4) (x:=12) (t:=3/5)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hn he <;> decide +kernel

theorem even15 (hn : 26 ≤ n) (he : Even n) : Uniform n 13 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 13]
  refine onward (b:=26) (d:=0) (i:=16) (w:=2) (x:=13) (t:=3/5)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hn he <;> decide +kernel

theorem even16 (hn : 30 ≤ n) (he : Even n) : Uniform n 14 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 14]
  refine onward (b:=30) (d:=0) (i:=18) (w:=1) (x:=14) (t:=3/5)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hn he <;> decide +kernel

theorem even17 (hn : 34 ≤ n) (he : Even n) : Uniform n 15 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 15]
  refine onward (b:=34) (d:=0) (i:=20) (w:=1) (x:=15) (t:=1/3)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hn he <;> decide +kernel

theorem even18 (hn : 38 ≤ n) (he : Even n) : Uniform n 16 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 16]
  refine onward (b:=38) (d:=0) (i:=23) (w:=1) (x:=16) (t:=1/3)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hn he <;> decide +kernel

theorem even19 (hn : 40 ≤ n) (he : Even n) : Uniform n 17 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 17]
  refine onward (b:=40) (d:=0) (i:=24) (w:=1) (x:=17) (t:=1/3)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hn he <;> decide +kernel

theorem even20 (hn : 42 ≤ n) (he : Even n) : Uniform n 18 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 18]
  refine onward (b:=42) (d:=0) (i:=25) (w:=1) (x:=18) (t:=1/3)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hn he <;> decide +kernel

theorem even21 (hn : 44 ≤ n) (he : Even n) : Uniform n 19 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 19]
  refine onward (b:=44) (d:=0) (i:=26) (w:=1) (x:=19) (t:=1/3)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hn he <;> decide +kernel

theorem even22 (hn : 48 ≤ n) (he : Even n) : Uniform n 20 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 20]
  refine onward (b:=48) (d:=0) (i:=29) (w:=1) (x:=20) (t:=1/3)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hn he <;> decide +kernel

theorem even23 (hn : 52 ≤ n) (he : Even n) : Uniform n 21 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 21]
  refine onward (b:=52) (d:=0) (i:=32) (w:=1) (x:=21) (t:=1/3)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hn he <;> decide +kernel

theorem even24 (hn : 56 ≤ n) (he : Even n) : Uniform n 22 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 22]
  refine onward (b:=56) (d:=0) (i:=35) (w:=1) (x:=22) (t:=1/3)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hn he <;> decide +kernel

end Checks

end OrdinaryLieb.Spectral
