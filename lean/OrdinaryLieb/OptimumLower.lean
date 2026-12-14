module
public import OrdinaryLieb.CappedGram

/-! Instantiate the Gaussian lower bound at the exact dual optimum. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Cap
open Real Finset Matrix ComplexConjugate Gauss
open scoped ComplexOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {a : κ → ι → ℂ} {W : Matrix ι ι ℂ} {t : κ → ℝ}

omit [DecidableEq ι] in
theorem permanent_scaled (a : κ → ι → ℂ) (ht : ∀ i, 0 < t i) :
    (scaled a t * (scaled a t)ᴴ).permanent.re = (∏ i, t i)*avg a 1 univ := by
  rw [gram_scale,permanent_rescale,Complex.re_ofReal_mul,← avg_one]
  have he : Complex.normSq (∏ i, roots t i) = ∏ i, t i := by
    rw [map_prod]
    exact prod_congr rfl fun i _ => by
      rw [roots,Complex.normSq_ofReal,← sq,sq_sqrt (ht i).le]
  rw [he,Complex.ofReal_re]
  rfl

omit [DecidableEq ι] in
theorem permanent_log (ha : ∀ i, energy (a i) = 1) (ht : ∀ i, 0 < t i) :
    let P := (scaled a t * (scaled a t)ᴴ).permanent.re
    0 < P ∧ log P = log (avg a 1 univ)+∑ i, log (t i) := by
  have hp := avg_pos ha (q:=1) (by intro i; simp) univ
  have hh := prod_pos (s:=univ) (fun i _ => ht i)
  dsimp only
  rw [permanent_scaled _ ht,log_mul hh.ne' hp.ne',log_prod (fun i _ => (ht i).ne'),add_comm]
  exact ⟨mul_pos hh hp,rfl⟩

namespace Optimum

omit [DecidableEq κ] in
theorem translation (h : Optimum a W) :
    ∃ M : Matrix ι ι ℂ, (∀ i, Radial.Scaled (noise a M i) (weights a W i)) ∧
      cost M = ∑ i, weights a W i*noise a M i/(26/5) := by
  obtain ⟨M,hM⟩ := factor_psd (h.psd.smul (show (0:ℝ) ≤ 15/4 by norm_num))
  have he (i : κ) : noise a M i = 15/4*test a W i := by
    rw [← test_gram,← hM,test_smul]
  refine ⟨M,fun i => ⟨energy_nonneg _,positive _ _ i,τ_le _,?_,?_⟩,?_⟩
  · rw [he,weights]
    linarith only [τ_bound (test a W i)]
  · intro hi
    rw [he,weights]
    linarith only [τ_eq hi]
  have ht : cost M = 15/4*(trace W).re := by
    rw [← Complex.ofReal_re (cost M),← gram_trace,← hM,trace_smul,Complex.real_smul,
      Complex.re_ofReal_mul]
  simp_rw [he,weights,← sum_div]
  have hh : (∑ i, τ (test a W i)*(15/4*test a W i)) =
      (15/4)*(∑ i, τ (test a W i)*test a W i) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [ht,hh,h.balance]
  ring

theorem small_energy (h : Optimum a W) (ha : ∀ i, energy (a i) = 1) :
    let H := rows a W*(rows a W)ᴴ
    0.055*Energy.offEnergy H ≤ log H.permanent.re := by
  obtain ⟨M,hM,he⟩ := h.translation
  have hh := gaussian_lower ha hM (h.cap ha) he
  have hl := (permanent_log ha (positive a W)).2
  rw [← hl,← off_energy a (fun i => (positive a W i).le)] at hh
  exact hh

end Optimum
end OrdinaryLieb.Cap
