module
public import LiebFurther.ReturnBound

/-! A projective measurement on the Hilbert space of permutation paths.
Its Born probabilities are the sector law on Gram inputs and the Young
transition probabilities on dephased sector inputs. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Young
open Finset Exchange Growth
open scoped Classical ComplexOrder

variable {n : ℕ} (μ ν : n.Partition) {A : Matrix (Fin n) (Fin n) ℂ}

def rightAction (x : Exchange.A n) : Matrix (SG n) (SG n) ℂ :=
  Matrix.of fun g h => (atG (g⁻¹*h) x : ℂ)

theorem rightAction_mul (x y : Exchange.A n) :
    rightAction (x*y) = rightAction x * rightAction y := by
  apply Matrix.ext
  intro g h
  have e (t : SG n) : atG (g⁻¹*h) (U t * y) = atG ((g*t)⁻¹*h) y := by
    rw [← reg_right,← reg_right y,mul_assoc,reg_comm, mul_assoc,← map_mul,
      mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, mul_assoc]
  have he : atG (g⁻¹*h) (x*y) = ∑ t : SG n, atG t x * atG ((g*t)⁻¹*h) y := by
    conv_lhs => rw [← expand x]
    simp only [sum_mul, map_sum, smul_mul_assoc, map_smul, smul_eq_mul, e]
  rw [Matrix.mul_apply]
  simp only [rightAction,Matrix.of_apply,he,Complex.ofReal_sum,Complex.ofReal_mul]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun t => ?_
  change _ = (atG (g⁻¹*(g*t)) x:ℂ) * _
  rw [inv_mul_cancel_left]
  rfl

def readout (μ : n.Partition) := rightAction (P μ)

theorem readout_sector : readout μ =
    ((pl μ:ℂ) * Fintype.card (SG n)) • sector (S μ) := by
  have hn : (Fintype.card (SG n) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply Matrix.ext
  intro g h
  simp only [readout,rightAction,Matrix.of_apply,atG_P,Complex.ofReal_mul,psi_g,X_char,
    ratio_rep, Matrix.smul_apply, smul_eq_mul, sector, pathState]
  field_simp

theorem readout_hermitian : (readout μ).IsHermitian := by
  rw [readout_sector]
  exact (sector_psd (S μ)).isHermitian.smul (by simp [IsSelfAdjoint])

theorem readout_idem : readout μ * readout μ = readout μ := by
  rw [readout,← rightAction_mul,P_sq]

theorem readout_orthogonal (hne : μ ≠ ν) : readout μ * readout ν = 0 := by
  rw [readout,readout,← rightAction_mul,P_orth hne]
  ext g h
  simp [rightAction]

theorem readout_sum (n : ℕ) : ∑ μ : n.Partition, readout μ = 1 := by
  apply Matrix.ext
  intro g h
  simp only [Matrix.sum_apply, readout,rightAction,Matrix.of_apply,
    ← Complex.ofReal_sum,← map_sum,sum_P,Matrix.one_apply]
  rw [← map_one (U (G := SG n)), atG_U]
  by_cases hh : g = h <;> simp [hh,inv_mul_eq_one, eq_comm]

theorem readout_trace : (readout μ).trace = (degree μ:ℂ)^2 := by
  rw [readout_sector, Matrix.trace_smul, sector_trace,smul_eq_mul,mul_one,
    pl,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_natCast]
  rw [Fintype.card_perm,Fintype.card_fin,div_mul_cancel₀ _ (by positivity)]

theorem gram_readout (ha : A.PosSemidef) :
    (gramState A * readout μ).trace = (sectorLaw A μ:ℂ) := by
  rw [readout_sector, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,mul_assoc,
    immanant_overlap,sectorLaw,Complex.ofReal_mul,likelihood_cast ha,X_char,value_rep]

theorem dephase_readout (u : ℝ) :
    (dephase u (sector (S μ)) * readout ν).trace = (q u μ ν:ℂ) := by
  rw [readout_sector, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,mul_assoc,
    sector,sector,dephase_path,path_overlap,q_complex, kernel,← pl_weight]
  simp only [X_char,ratio_rep,atten,score_inv]
  congr 1
  apply sum_congr rfl
  intro g _
  ring

/-- Read the sector and prepare the uniform state in that sector.
The resulting channel on path states is exactly conjugacy averaging. -/
theorem prepare_after_readout (ha : A.PosSemidef) :
    ∑ μ, (gramState A * readout μ).trace • sector (S μ) =
    pathState (classMean (word A)) := by
  apply Matrix.ext
  intro g h
  simp only [Matrix.sum_apply,Matrix.smul_apply,gram_readout _ ha,smul_eq_mul,sectorLaw,
    Complex.ofReal_mul,likelihood_cast ha,sector,pathState,Matrix.of_apply,classMean_fourier,
    word_coefficient,mul_div_assoc',sum_div]
  simp only [X_char,ratio_rep]
end OrdinaryLieb.Young
