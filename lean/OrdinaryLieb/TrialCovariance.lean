module
public import OrdinaryLieb.GaussianEntropy

/-! The full covariance and its one-label variances under dual scaling. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Cap
open Real Finset Matrix ComplexConjugate Gauss
open scoped ComplexOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {a : κ → ι → ℂ} {W : Matrix ι ι ℂ} {t : κ → ℝ}

omit [Fintype κ] [DecidableEq κ] in
theorem test_one (a : κ → ι → ℂ) (i : κ) :
    test a 1 i = energy (a i) := by rw [test,one_mulVec,aa_star,Complex.ofReal_re]

omit [Fintype κ] [DecidableEq κ] [DecidableEq ι] in
theorem test_mat (M : Matrix κ ι ℂ) (W : Matrix ι ι ℂ) (i : κ) :
    test (fun j => M j) W i = ((M*W*Mᴴ) i i).re := by
  unfold test
  rw [dotProduct_mulVec]
  rfl

omit [Fintype κ] [DecidableEq κ] [DecidableEq ι] in
theorem test_scaled (a : κ → ι → ℂ) (W : Matrix ι ι ℂ) (ht : ∀ i, 0 ≤ t i) (i : κ) :
    test (fun j => scaled a t j) W i = t i * test a W i := by
  have he : scaled a t i = roots t i • a i := rfl
  unfold test
  dsimp only
  rw [he,star_smul,mulVec_smul,smul_dotProduct,dotProduct_smul]
  rw [smul_smul,smul_eq_mul,Complex.star_def,Complex.mul_conj,roots,Complex.normSq_ofReal,← sq,
    sq_sqrt (ht i),Complex.re_ofReal_mul]

namespace Optimum

def source (a : κ → ι → ℂ) (W : Matrix ι ι ℂ) := (rows a W)ᴴ*rows a W
def cov (a : κ → ι → ℂ) (W : Matrix ι ι ℂ) := 1+(0.7:ℝ) • source a W + (1.6:ℝ) • W
def share (a : κ → ι → ℂ) (W : Matrix ι ι ℂ) (i : κ) :=
  weights a W i * test a W i

omit [DecidableEq κ] in
theorem cov_pos (h : Optimum a W) : (cov a W).PosDef :=
  (PosDef.one.add_posSemidef ((posSemidef_conjTranspose_mul_self (rows a W)).smul
    (show (0:ℝ) ≤ 0.7 by norm_num))).add_posSemidef (h.psd.smul (by norm_num))

omit [DecidableEq κ] in
theorem log_cov (h : Optimum a W) : 0.295*(trace (source a W)).re ≤ log (cov a W).det.re := by
  apply log_det (S:=source a W) h.cov_pos (posSemidef_conjTranspose_mul_self _) (spectral_cap h)
  rw [cov,add_sub_cancel_left]
  exact h.psd.smul (by norm_num)

omit [DecidableEq κ] [DecidableEq ι] in
theorem source_trace (ha : ∀ i, energy (a i) = 1) (W : Matrix ι ι ℂ) :
    (trace (source a W)).re = ∑ i, weights a W i := by
  rw [source,trace_mul_comm,gram_trace,Complex.ofReal_re]
  unfold cost rows
  exact sum_congr rfl fun i _ => by rw [scaled_energy a (fun j => (positive _ _ j).le),ha,mul_one]

omit [DecidableEq κ] in
theorem trace_credit (h : Optimum a W) (ha : ∀ i, energy (a i) = 1) :
    (trace (cov a W)).re-Fintype.card ι-log (cov a W).det.re ≤
      ∑ i, (0.405*weights a W i+1.6*share a W i/(26/5)) := by
  have he := h.log_cov
  have hh : (∑ i, share a W i) = 26/5*(trace W).re := h.balance
  rw [sum_add_distrib,← sum_div,← mul_sum,← mul_sum,hh,← source_trace ha]
  rw [cov,trace_add,trace_add,trace_smul,trace_smul,trace_one,Complex.add_re,Complex.add_re,
    Complex.natCast_re,Complex.real_smul,Complex.real_smul,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  unfold cov at he
  linarith only [he]

theorem variance_eq (ha : ∀ i, energy (a i) = 1) (W : Matrix ι ι ℂ) (i : κ) :
    test (fun j => rows a W j) (cov a W) i =
      weights a W i+0.7*((weights a W i)^2+spent a (weights a W) i)+1.6*share a W i := by
  have hp (j : κ) := (positive a W j).le
  have hs : test (fun j => rows a W j) (source a W) i =
      (weights a W i)^2+spent a (weights a W) i := by
    rw [test_mat,source,← Matrix.mul_assoc,Matrix.mul_assoc (rows a W*(rows a W)ᴴ)]
    exact congrArg Complex.re (gram_row ha hp i)
  rw [cov,test_add,test_add,test_smul,test_smul,hs,test_one,rows,test_scaled a W hp,
    scaled_energy a hp,ha,mul_one,share]

end Optimum
end OrdinaryLieb.Cap
