module
public import OrdinaryLieb.TrialCovariance

/-! Large and small energy estimates at the same dual optimum. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Cap.Optimum
open Real Finset Matrix ComplexConjugate Gauss
open scoped ComplexOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {a : κ → ι → ℂ} {W : Matrix ι ι ℂ}

omit [DecidableEq κ] in
theorem share_nn (h : Optimum a W) (i : κ) : 0 ≤ share a W i :=
  mul_nonneg (positive _ _ i).le (test_psd _ h.psd i)

omit [DecidableEq ι] in
theorem spent_nn (a : κ → ι → ℂ) (W : Matrix ι ι ℂ) (i : κ) :
    0 ≤ spent a (weights a W) i := by
  exact sum_nonneg fun j _ => mul_nonneg (mul_nonneg (positive _ _ i).le (positive _ _ j).le)
    (link_nn _ _ _)

theorem variance_pos (h : Optimum a W) (ha : ∀ i, energy (a i) = 1) (i : κ) :
    0 < test (fun j => rows a W j) (cov a W) i := by
  rw [variance_eq ha]
  have := h.share_nn i
  have := positive a W i
  have := spent_nn a W i
  positivity

theorem large_term (h : Optimum a W) (ha : ∀ i, energy (a i) = 1) (i : κ) :
    0.225*spent a (weights a W) i - 0.455 +
      (0.405*weights a W i+1.6*share a W i/(26/5)) ≤
      log (test (fun j => rows a W j) (cov a W) i)-eulerMascheroniConstant := by
  rw [variance_eq ha,← add_assoc]
  exact covariance_scalar (positive a W i) (τ_le _) (h.share_nn i) (τ_bound _)
    (fun hi => τ_eq hi) (spent_nn _ _ i) (h.cap ha i)

theorem large_energy (h : Optimum a W) (ha : ∀ i, energy (a i) = 1) :
    let H := rows a W*(rows a W)ᴴ
    0.225*Energy.offEnergy H - 0.455*Fintype.card κ ≤ log H.permanent.re := by
  have hp := (permanent_log ha (positive a W)).1
  have he : avg (fun i => rows a W i) 1 univ = (rows a W*(rows a W)ᴴ).permanent.re :=
    congrArg Complex.re (avg_one (rows a W))
  have ht := covariance_bound h.cov_pos (fun i => rows a W i) (h.variance_pos ha)
    (he.symm ▸ hp)
  rw [he] at ht
  have hh := sum_le_sum (s:=univ) fun i _ => h.large_term ha i
  rw [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at hh
  dsimp only
  rw [rows,off_energy a (fun i => (positive a W i).le)]
  unfold rows at *
  linarith only [hh,ht,h.trace_credit ha]

theorem gaussian (h : Optimum a W) (ha : ∀ i, energy (a i) = 1) :
    let H := rows a W*(rows a W)ᴴ
    exp (Energy.lower (Fintype.card κ) (Energy.offEnergy H)) ≤ H.permanent.re := by
  apply (le_log_iff_exp_le (permanent_log ha (positive a W)).1).mp
  apply max_le
  · convert h.small_energy ha using 1
    unfold Energy.rate
    norm_num
    rfl
  · convert h.large_energy ha using 1
    norm_num
    rfl

theorem scaled_plan (h : Optimum a W) (ha : ∀ i, energy (a i) = 1) :
    Energy.Scaled (rows a W*(rows a W)ᴴ) := by
  have hd (i : κ) : (rows a W*(rows a W)ᴴ) i i ≤ 1 := by
    rw [gram_diag,rows,scaled_energy a (fun j => (positive _ _ j).le),ha,mul_one]
    exact Complex.le_def.mpr ⟨τ_le _,rfl⟩
  exact ⟨hd,Energy.matching_gram (posSemidef_self_mul_conjTranspose _) hd h.ceiling,
    h.gaussian ha⟩

end OrdinaryLieb.Cap.Optimum
