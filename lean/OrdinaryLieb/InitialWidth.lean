module
public import OrdinaryLieb.ExactArithmetic

/-! Bridge the real inequalities for regular widths to rational products on the initial row. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d w : ℕ} {x t y : ℚ}


namespace Checks

def floorV (b d : ℕ) : ℚ := if d=0 then 2 else 2*(2*b-1)/(b+1:ℚ)
def scalar (b d j : ℕ) (x t : ℚ) :=
  t * (a b x (b-j) / (binom b (b-d):ℚ)) /
    product (fun i => f (b-d) (b-d+(j-1)/2) i x) 0 (j-d) * floorV b d

theorem cast_floorV (b d : ℕ) : (floorV b d : ℝ) = vFloor b d := by
  unfold floorV vFloor
  split <;> simp

theorem cast_scalar (b d j : ℕ) (x t : ℚ) :
    (scalar b d j x t : ℝ) = coarse b d j x t := by
  simp only [scalar,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,cast_a,cast_range,cast_f,
    cast_floorV,binom_eq,coarse,unitWt,fee]

theorem funded (hf : 1 ≤ total (fun j => scalar b d j x t) i w) : Funded b d i w x t := by
  unfold Funded
  simpa only [Rat.cast_one,cast_total,cast_scalar] using (Rat.cast_le (K:=ℝ)).mpr hf

theorem start_t (ht : t ≤ 3/4 ∨ t ≤ 9/10 ∧ 2*(x+2) ≤ b) :
    (t:ℝ) ≤ 3/4 ∨ (t:ℝ) ≤ 9/10 ∧ 2*((x:ℝ)+2) ≤ b := by
  rcases ht with ht|⟨ht,he⟩
  · left;simpa using (Rat.cast_le (K:=ℝ)).mpr ht
  exact Or.inr ⟨by simpa using (Rat.cast_le (K:=ℝ)).mpr ht,by exact_mod_cast he⟩

theorem initial (hd : d ≤ 1) (hi : d ≤ i) (hw : i+w ≤ b)
    (ht : 0 ≤ t) (ht' : t ≤ 3/4 ∨ t ≤ 9/10 ∧ 2*(x+2) ≤ b)
    (he : Even (b-d)) (hr : 1 ≤ (1-t)*r b x (b-(d+2)))
    (hf : 1 ≤ total (fun j => scalar b d j x t) i w) : Uniform b x := by
  refine regular_width hd hi hw (by exact_mod_cast ht) ?_ he (easy hr) (funded hf)
  exact start_t ht'

theorem onward (hb : 10 ≤ b) (hd : d ≤ 1) (hi : d ≤ i) (hw : i+w ≤ b)
    (hx : 0 ≤ x) (hh : 2*x ≤ b+10) (hj : x+d ≤ i) (ht : 0 ≤ t)
    (ht' : t ≤ 3/4 ∨ t ≤ 9/10 ∧ 2*(x+2) ≤ b)
    (hr : 1 ≤ (1-t)*r b x (b-(d+2)))
    (hf : 1 ≤ total (fun j => scalar b d j x t) i w)
    (hn : b ≤ n) (he : Even (n-d)) : Uniform n x := by
  refine regular_from hb hd hi hw (by exact_mod_cast hx) (by exact_mod_cast hh) (by exact_mod_cast hj) (by exact_mod_cast ht) (start_t ht')
    (easy hr) (funded hf) hn he

theorem last_odd (hb : 10 ≤ b) (hx : 0 ≤ x) (hh : 2*x ≤ b+10)
    (hr : 1 ≤ r b x (b-1)) (hn : b ≤ n) (he : Even (n-1)) : Uniform n x := by
  exact endpoint_from hb (by exact_mod_cast hx) (by exact_mod_cast hh) (endpoint hr) hn he

end Checks

end OrdinaryLieb.Spectral
