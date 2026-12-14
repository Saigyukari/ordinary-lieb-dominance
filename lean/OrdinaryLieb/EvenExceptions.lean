module
public import OrdinaryLieb.PriceArithmetic

/-! The two short even rows use the same six marks. The tangents have exactly opposite slopes. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d w : ℕ} {x t y : ℚ}


namespace Checks

def portion (b l : ℕ) (x t y : ℚ) :=
  credit b b l x t y * k b b l y / (amp b b l x y * g b b l x y)
def payoff (b l : ℕ) (x t y : ℚ) :=
  portion b l x t y * amp b b l x y + credit b b l x t y

theorem cast_portion (b l : ℕ) (x t y : ℚ) :
    (portion b l x t y : ℝ) = share b b l x t y := by
  have hd : b-b ≤ b-l := by omega
  rw [portion,Rat.cast_div,Rat.cast_mul,Rat.cast_mul,cast_credit hd,cast_k hd,cast_amp hd,cast_g hd,share]

theorem cast_payoff (b l : ℕ) (x t y : ℚ) :
    (payoff b l x t y : ℝ) = flat b b l x t y := by
  have hd : b-b ≤ b-l := by omega
  rw [payoff,Rat.cast_add,Rat.cast_mul,cast_portion,cast_amp hd,cast_credit hd,flat]

theorem balanced (he : Even b) (hw : w < b) (hy : 0 ≤ y) (hy' : y ≤ x)
    (ht : 0 ≤ t) (ht' : t ≤ 3/4) (hr : 1 ≤ (1-t)*r b x (b-2))
    (h₁ : total (fun l => portion b l x t y) 1 w ≤ 1-t)
    (h₂ : 1 ≤ total (fun l => payoff b l x t y) 1 w) : Uniform b x := by
  refine balanced_width (t:=t) (y:=y) he hw (by exact_mod_cast hy) (by exact_mod_cast hy') (by exact_mod_cast ht)
    (by simpa using (Rat.cast_le (K:=ℝ)).mpr ht') (easy hr) ?_ ?_
  · simpa only [Rat.cast_sub,Rat.cast_one] using cast_total_le (fun l _ => cast_portion b l x t y) h₁
  simpa only [Rat.cast_one] using cast_total_ge (fun l _ => cast_payoff b l x t y) h₂

theorem even12at12 : Uniform 12 10 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 10]
  refine balanced (w:=6) (t:=43/100) (y:=41/10) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

theorem even12at14 : Uniform 14 10 := by
  rw [← Rat.cast_ofNat (α:=ℝ) 10]
  refine balanced (w:=6) (t:=43/100) (y:=5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

end Checks

end OrdinaryLieb.Spectral
