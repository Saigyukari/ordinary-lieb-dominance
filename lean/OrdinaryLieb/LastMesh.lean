module
public import OrdinaryLieb.WideThreshold

/-! Include the last cell. The primitive is continuous up to the endpoint where its derivative diverges. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {b q l d i j : ℕ} {x y z v u s t r : ℝ}

open Real
open Energy (ent)

theorem h_cont : Continuous hRate := by
  have he : Continuous ent := continuous_mul_log
  unfold hRate
  fun_prop

theorem reference_full (hb : 68 ≤ b) (hq : q ≤ b) :
    b * hRate ((q:ℝ)/b) ≤ log (R b (wideRef b) q) := by
  rcases hq.eq_or_lt with rfl|hq
  · have hp : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
    have hv : q-1 < q := by omega
    have ht := reference_rate hb hv
    let a := ((q-1:ℕ):ℝ)/q
    have ha : 0 ≤ a := by unfold a;positivity
    have he : a < 1 := (div_lt_one hp).mpr (by exact_mod_cast hv)
    obtain ⟨y,hy,hd⟩ := exists_hasDerivAt_eq_slope hRate (fun t => log (hRatio t)) he
      h_cont.continuousOn (fun _ h => h_deriv (ha.trans h.1.le) h.2)
    have hu := log_le_log (h_pos (ha.trans hy.1.le) hy.2)
      ((h_decr ha hy.1.le hy.2).trans (hRatio_le hb hv))
    have hw : 1-a = (q:ℝ)⁻¹ := by
      unfold a
      rw [Nat.cast_sub (by omega),Nat.cast_one];field_simp;ring
    rw [hd,hw,div_inv_eq_mul] at hu
    rw [div_self hp.ne',show R q (wideRef q) q = R q (wideRef q) (q-1)*ratio q (wideRef q) (q-1)
      from by rw [← R_succ,Nat.sub_add_cancel (by omega)],log_mul
        (R_pos (by omega) (ref_nonneg hb) hv.le).ne' (ratio_pos (by omega) (ref_nonneg hb) hv).ne']
    unfold a at hu
    linarith only [ht,hu]
  exact reference_rate hb hq

end OrdinaryLieb.Spectral
