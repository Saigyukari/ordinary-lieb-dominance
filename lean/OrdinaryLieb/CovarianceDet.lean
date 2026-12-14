module
public import OrdinaryLieb.CovarianceScalar

/-! Bound the log determinant in the eigenbasis of the full covariance.
No commuting assumption on the two positive summands is needed. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Cap
open Real Matrix Finset ComplexConjugate
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M S : Matrix ι ι ℂ}

theorem det_spectral (hm : M.PosDef) :
    M.det.re = ∏ i, hm.isHermitian.eigenvalues i := by
  rw [hm.isHermitian.det_eq_prod_eigenvalues]
  change (∏ i, (hm.isHermitian.eigenvalues i:ℂ)).re = _
  rw [← Complex.ofReal_prod,Complex.ofReal_re]

theorem det_positive (hm : M.PosDef) : 0 < M.det.re := by
  rw [det_spectral hm]
  exact prod_pos fun i _ => hm.eigenvalues_pos i

theorem log_det (hm : M.PosDef) (hs : S.PosSemidef)
    (hc : ((26/5:ℝ) • (1:Matrix ι ι ℂ)-S).PosSemidef)
    (hd : (M-(1+(0.7:ℝ) • S)).PosSemidef) :
    0.295*(trace S).re ≤ log M.det.re := by
  let U : Matrix ι ι ℂ := hm.isHermitian.eigenvectorUnitary
  have h1 : Uᴴ*U = 1 := hm.isHermitian.eigenvectorUnitary.property.1
  have h2 : U*Uᴴ = 1 := hm.isHermitian.eigenvectorUnitary.property.2
  have hM : Uᴴ*M*U = diagonal fun i => (hm.isHermitian.eigenvalues i:ℂ) := by
    have h := hm.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply,Unitary.coe_star,star_star] at h
    exact h
  have hS : trace S = trace (Uᴴ*S*U) := by
    rw [trace_mul_cycle,h2,Matrix.one_mul]
  have hL := hc.conjTranspose_mul_mul_same U
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,Matrix.smul_mul,h1] at hL
  have hH := hd.conjTranspose_mul_mul_same U
  rw [Matrix.mul_sub,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.sub_mul,
    Matrix.add_mul,Matrix.smul_mul,h1,hM] at hH
  rw [hS,det_spectral hm,log_prod (fun i _ => (hm.eigenvalues_pos i).ne'),
    trace,Complex.re_sum,mul_sum]
  apply sum_le_sum
  intro i _
  have ht := (Complex.nonneg_iff.mp ((hs.conjTranspose_mul_mul_same U).diag_nonneg (i:=i))).1
  have hu := (Complex.nonneg_iff.mp (hL.diag_nonneg (i:=i))).1
  have hv := (Complex.nonneg_iff.mp (hH.diag_nonneg (i:=i))).1
  simp only [Matrix.sub_apply,Matrix.smul_apply,one_apply_eq,Matrix.add_apply,Complex.sub_re,Complex.add_re,
    Complex.one_re,Complex.real_smul,Complex.re_ofReal_mul,diagonal_apply_eq,
    Complex.ofReal_re] at hu hv
  apply (spectral_chord ht (by linarith only [hu])).trans
  exact log_le_log (by positivity) (by linarith only [hv])

end OrdinaryLieb.Cap
