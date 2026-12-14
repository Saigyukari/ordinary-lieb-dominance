module
public import OrdinaryLieb.SmallEnergy
public import OrdinaryLieb.CenteredGram

/-! A differentiable dual potential for the spectral cap. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Cap
open Real Filter Set Topology

def φ (s : ℝ) := if s ≤ 1 then s else 1+log s
def τ (s : ℝ) := if s ≤ 1 then (1:ℝ) else 1/s

variable {s r : ℝ}

theorem φ_below (h : s ≤ 1) : φ s = s := by simp [φ,h]
theorem φ_above (h : 1 ≤ s) : φ s = 1+log s := by
  rcases h.eq_or_lt with he|he
  · simp [φ,← he]
  simp [φ,not_le.mpr he]

theorem φ_deriv (s : ℝ) : HasDerivAt φ (τ s) s := by
  rcases lt_trichotomy s 1 with h|h|h
  · rw [τ,ite_eq_left h.le]
    apply (hasDerivAt_id' s).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht using φ_below (le_of_lt ht)
  · subst s
    have h1 : HasDerivWithinAt φ 1 (Iic 1) 1 :=
      (hasDerivAt_id' _).hasDerivWithinAt.congr_of_mem (fun _ h => φ_below h) le_rfl
    have h2 : HasDerivAt (fun t => 1+log t) 1 1 := by
      simpa using (hasDerivAt_log one_ne_zero).const_add 1
    have h3 : HasDerivWithinAt φ 1 (Ici 1) 1 :=
      h2.hasDerivWithinAt.congr_of_mem (fun _ h => φ_above h) le_rfl
    simpa [τ,Iic_union_Ici] using h1.union h3
  rw [τ,ite_eq_right (not_le.mpr h),one_div]
  apply ((hasDerivAt_log (show s ≠ 0 by linarith)).const_add 1).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds h] with t ht using φ_above (le_of_lt ht)

theorem φ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun s => (φ_deriv s).continuousAt

theorem φ_small (hs : 0 ≤ s) (hr : 1 ≤ r) : φ s ≤ s/r + r := by
  have hp : 0 < r := by linarith
  rcases le_total s 1 with h|h
  · rw [φ_below h]
    linarith [div_nonneg hs hp.le]
  have ht : 0 < s := by linarith
  rw [φ_above h]
  have he := log_le_sub_one_of_pos (div_pos ht hp)
  rw [log_div ht.ne' hp.ne'] at he
  linarith [log_le_sub_one_of_pos hp]

theorem τ_positive (s : ℝ) : 0 < τ s := by
  unfold τ
  split
  · norm_num
  exact one_div_pos.mpr (by linarith)

theorem τ_le (s : ℝ) : τ s ≤ 1 := by
  unfold τ
  split
  · exact le_rfl
  exact div_le_self zero_le_one (by linarith)

theorem τ_bound (s : ℝ) : τ s*s ≤ 1 := by
  unfold τ
  split
  · simpa using (by assumption : s ≤ 1)
  rw [one_div_mul_cancel (by linarith)]

theorem τ_eq (h : τ s < 1) : τ s*s = 1 := by
  unfold τ at *
  split at h <;> rename_i hs
  · exact False.elim (lt_irrefl _ h)
  rw [ite_eq_right hs,one_div_mul_cancel (by linarith)]

theorem right_deriv {f : ℝ → ℝ} (hd : HasDerivAt f s 0) (h : ∀ u : ℝ, 0 < u → f u ≤ f 0) :
    s ≤ 0 := by
  apply le_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [zero_add,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hu)) (sub_nonpos.mpr (h u hu))

end OrdinaryLieb.Cap
