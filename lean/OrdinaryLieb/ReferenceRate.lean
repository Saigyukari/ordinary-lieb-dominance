module
public import OrdinaryLieb.LogMesh

/-! The reference quotient has a decreasing continuum ratio. The discrete shifts all help in pairs. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {b q l d i j : ℕ} {x y z v u s t r : ℝ}

open Real
open Energy (ent)

def hRate (u : ℝ) := ent 3.37-ent (3.37-u)-ent (1-u)-ent 2+ent (2-u)-ent (0.37+u)+ent 0.37
def hRatio (u : ℝ) := ((3.37-u)/(0.37+u))*((1-u)/(2-u))

theorem h_pos (hx : 0 ≤ x) (hu : x < 1) : 0 < hRatio x :=
  mul_pos (div_pos (by linarith) (by linarith)) (div_pos (by linarith) (by linarith))

theorem h_decr (hx : 0 ≤ x) (h : x ≤ y) (hu : y < 1) : hRatio y ≤ hRatio x := by
  refine mul_le_mul (div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith))
    ?_ (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith))
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem h_deriv (hx : 0 ≤ x) (hu : x < 1) : HasDerivAt hRate (log (hRatio x)) x := by
  have hi := hasDerivAt_id' x
  have hd (v : ℝ) (hv : x < v) :=
    (ent_deriv (sub_pos.mpr hv)).comp x (hi.const_sub v)
  have hh := (ent_deriv (show 0 < 0.37+x by linarith)).comp x (hi.const_add 0.37)
  have he := ((((((hd 3.37 (by linarith)).const_sub (ent 3.37)).sub (hd 1 hu)).sub_const
    (ent 2)).add (hd 2 (by linarith))).sub hh).add_const (ent 0.37)
  convert he using 1
  · rfl
  rw [hRatio,log_mul (div_pos (by linarith) (by linarith)).ne'
    (div_pos (by linarith) (by linarith)).ne',log_div (by linarith) (by linarith),
    log_div (by linarith) (by linarith)]
  ring

theorem ref_nonneg (hb : 68 ≤ b) : 0 ≤ wideRef b := by
  unfold wideRef
  linarith [show (68:ℝ) ≤ b by exact_mod_cast hb]

theorem hRatio_le (hb : 68 ≤ b) (hi : i < b) :
    hRatio ((i:ℝ)/b) ≤ ratio b (wideRef b) i := by
  have ht : (68:ℝ) ≤ b := by exact_mod_cast hb
  have hi' : (i:ℝ) < b := by exact_mod_cast hi
  have hn := Nat.cast_nonneg (α:=ℝ) i
  have hp : 0 < (b:ℝ) := by linarith
  have h₁ : hRatio ((i:ℝ)/b) = (3.37*b-i)/(2*b-i) * (((b:ℝ)-i)/(0.37*b+i)) := by
    rw [hRatio]
    field_simp
  rw [h₁,ratio,wideRef]
  refine mul_le_mul ?_ (div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith))
    (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith))
  rw [div_le_div_iff₀ (by linarith) (denom_pos (by omega) hi)]
  linarith

theorem reference_rate (hb : 68 ≤ b) (hq : q < b) :
    b * hRate ((q:ℝ)/b) ≤ log (R b (wideRef b) q) := by
  have hp : (0:ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hu : (q:ℝ)/b < 1 := (div_lt_one hp).mpr (by exact_mod_cast hq)
  have hm (i : ℕ) (hi : i < q) := hi.trans hq
  have h0 : hRate 0 = 0 := by norm_num [hRate,ent]
  rw [← sub_zero (hRate _),← h0]
  refine log_mesh_range hRate (fun t => log (hRatio t)) _ hp
    (fun i hi => ratio_pos (by omega) (ref_nonneg hb) (hm i hi))
    (fun _ hy => h_deriv hy.1 (hy.2.trans_lt hu)) ?_ ?_
  · intro i hi
    exact log_le_log (h_pos (by positivity) ((div_lt_one hp).mpr (by exact_mod_cast hm i hi)))
      (hRatio_le hb (hm i hi))
  intro x hx y hy he
  exact log_le_log (h_pos hy.1 (hy.2.trans_lt hu)) (h_decr hx.1 he (hy.2.trans_lt hu))

end OrdinaryLieb.Spectral
