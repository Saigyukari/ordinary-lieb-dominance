module
public import OrdinaryLieb.SystemBound
public import OrdinaryLieb.Reduction
public import OrdinaryLieb.ColorClose

/-! Center a scaled Gram matrix at half its spectral ceiling. Its
off-diagonal entries remain unchanged, including their complex phases. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb
open Finset Matrix Equiv Young
open scoped ComplexOrder
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℂ} {V : Matrix κ ι ℂ} {b : ℝ}

omit [DecidableEq ι] in
theorem gram_square (h : (b • (1 : Matrix κ κ ℂ) - V*Vᴴ).PosSemidef) :
    (b • (Vᴴ*V) - (Vᴴ*V)*(Vᴴ*V)).PosSemidef := by
  simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,
    Matrix.mul_assoc] using h.conjTranspose_mul_mul_same V

namespace Walk

omit [DecidableEq ι] in
theorem dot_sq (x : ι → ℂ) :
    star x ⬝ᵥ x = ((∑ i, ‖x i‖^2 : ℝ):ℂ) := by
  rw [dotProduct,Complex.ofReal_sum]
  exact sum_congr rfl fun i _ => by
    rw [Pi.star_apply,Complex.star_def,mul_comm,Complex.mul_conj,Complex.sq_norm]

theorem norm_bound (h : ((b^2) • (1 : Matrix ι ι ℂ)-Aᴴ*A).PosSemidef) :
    Bounded A b := by
  intro x
  have he := h.dotProduct_mulVec_nonneg x
  rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
    ← mulVec_mulVec,dotProduct_mulVec _ Aᴴ,← star_mulVec,dot_sq,dot_sq,
    Complex.real_smul,← Complex.ofReal_mul,← Complex.ofReal_sub] at he
  exact sub_nonneg.mp (show 0 ≤ b^2 * ∑ i, ‖x i‖^2 - ∑ i, ‖(A *ᵥ x) i‖^2 from (Complex.nonneg_iff.mp he).1)

theorem center_bound (h : A.IsHermitian) (hh : ((2*b) • A-A*A).PosSemidef) :
    Bounded (A-b • (1 : Matrix ι ι ℂ)) b := by
  apply norm_bound
  rw [conjTranspose_sub,conjTranspose_smul,h.eq,conjTranspose_one,star_trivial,
    sub_mul,mul_sub,mul_sub,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul,Matrix.one_mul,smul_smul,← sq b]
  rw [two_mul,add_smul] at hh
  convert hh using 1
  abel

theorem cost_complete (A : Matrix ι ι ℂ) : cost (Energy.completeDiag A) = Energy.offEnergy A := by
  rw [cost,Fintype.sum_prod_type,Energy.offEnergy]
  refine sum_congr rfl fun i _ => ?_
  symm
  refine sum_subset_zero_on_sdiff (subset_univ _) ?_ ?_
  · intro j hj
    have := (mem_sdiff.mp hj).2
    simp at this
    simp [charge,this]
  · intro j hj
    have hi := (mem_erase.mp hj).1.symm
    simp [charge,hi,Energy.completeDiag,Complex.sq_norm]

end Walk

namespace Energy

theorem matching_gram (ha : A.PosSemidef) (hd : ∀ i, A i i ≤ 1)
    (hc : ((26/5:ℝ) • A - A*A).PosSemidef) : Matching (completeDiag A) (offEnergy A) := by
  have he := completeDiag_corr ha hd
  have hb := Walk.center_bound (b := (26/5)/2) ha.isHermitian (by
    rw [show (2:ℝ)*(26/5/2)=26/5 by norm_num]; exact hc)
  rw [← Walk.cost_complete]
  exact Walk.matching hb he.psd.isHermitian he.unit
    (fun i j hij => by simp [completeDiag,hij])

variable {n h w : ℕ} {Λ : n.Partition}

theorem diagram_coefficients (v : Window Λ h w) (r : Envelope.Region h w) :
    Coefficients (Fintype.card (Fin n)) (idx n) (D (S Λ)) := by
  obtain ⟨p,f⟩ := Line.covering r
  rw [Fintype.card_fin]
  exact (f.colored v (f.return_bound v)).coefficients v r f.cut

theorem diagram_upper (v : Window Λ h w) (r : Envelope.Region h w)
    {B : Matrix (Fin n) (Fin n) ℂ} (ha : B.PosSemidef) (hd : ∀ i, B i i ≤ 1)
    (hc : ((26/5:ℝ) • B - B*B).PosSemidef) :
    (immanant (S Λ) B).re ≤ Real.exp (lower n (offEnergy B)) := by
  have hu := immanant_le_poly (S Λ) (matching_gram ha hd hc)
  rw [Fintype.card_fin] at hu
  exact (Complex.le_def.mp (immanant_mono (S Λ) ha (completeDiag_psd hd))).1.trans
    (hu.trans (energy_bound v r (offEnergy_nonneg B)))

end Energy
end OrdinaryLieb
