module
public import OrdinaryLieb.DualConditions

/-! A simultaneous scaling of the permanent, the matching energy and the
spectral cap. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Cap
open Real Finset Matrix ComplexConjugate Gauss
open scoped ComplexOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {a : κ → ι → ℂ} {W : Matrix ι ι ℂ} {t : κ → ℝ}

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem roots_nn (ht : ∀ i, 0 < t i) (i : κ) : roots t i ≠ 0 := by
  have := ht i
  unfold roots
  positivity

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem gram_scale (a : κ → ι → ℂ) (t : κ → ℝ) :
    scaled a t * (scaled a t)ᴴ = rescale (roots t) (Matrix.of a*(Matrix.of a)ᴴ) := by
  ext i j
  simp [scaled,rescale,vecMulVec,hadamard_apply,Matrix.mul_apply,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq ι] [Fintype κ] in
theorem gram_link (a : κ → ι → ℂ) (ht : ∀ i, 0 ≤ t i) (i j : κ) :
    link (fun i => scaled a t i) i j = interaction a t i j := by
  by_cases hi : i = j
  · simp [hi,link,interaction]
  have he k : scaled a t k = roots t k • a k := rfl
  simp only [interaction,link,hi,↓reduceIte,he,corr_scalar,corr_scalar',norm_mul,mul_pow,
    roots,Complex.conj_ofReal,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),
    sq_sqrt (ht i),sq_sqrt (ht j)]
  ring

omit [DecidableEq ι] in
theorem spent_off (a : κ → ι → ℂ) (ht : ∀ i, 0 ≤ t i) (i : κ) :
    spent a t i = ∑ j ∈ univ.erase i, Complex.normSq ((scaled a t*(scaled a t)ᴴ) i j) := by
  unfold spent
  rw [← sum_erase_eq_sub (f:=interaction a t i) (mem_univ i) |>.trans
      (by simp [interaction,link] : ∑ j, interaction a t i j - interaction a t i i =
        ∑ j, interaction a t i j)]
  apply sum_congr rfl
  intro j hj
  rw [← gram_link a ht,link_swap,link,ite_eq_right (mem_erase.mp hj).1,
    Complex.normSq_eq_norm_sq]
  rfl

omit [DecidableEq ι] in
theorem off_energy (a : κ → ι → ℂ) (ht : ∀ i, 0 ≤ t i) :
    Energy.offEnergy (scaled a t*(scaled a t)ᴴ) = ∑ i, spent a t i := by
  simp_rw [spent_off a ht]
  rfl

omit [DecidableEq ι] in
theorem gram_row (ha : ∀ i, energy (a i) = 1) (ht : ∀ i, 0 ≤ t i) (i : κ) :
    let b := scaled a t
    let H := b*bᴴ
    (H*H) i i = ((t i^2+spent a t i:ℝ):ℂ) := by
  let b := scaled a t
  let H := b*bᴴ
  have hH : H.IsHermitian := (posSemidef_self_mul_conjTranspose b).isHermitian
  change (H*H) i i = _
  rw [Matrix.mul_apply,← add_sum_erase _ _ (mem_univ i),spent_off a ht,Complex.ofReal_add,
    Complex.ofReal_sum]
  congr 1
  · rw [show H i i = (t i:ℂ) by rw [show H = scaled a t*(scaled a t)ᴴ from rfl,gram_diag,
      scaled_energy a ht,ha,mul_one], Complex.ofReal_pow,sq]
  exact sum_congr rfl fun j _ => by
    rw [← hH.apply j i,Complex.star_def,Complex.mul_conj]

omit [DecidableEq ι] in
theorem gram_rows (ha : ∀ i, energy (a i) = 1) (ht : ∀ i, 0 ≤ t i)
    (hh : let H := scaled a t*(scaled a t)ᴴ
          ((26/5:ℝ) • H - H*H).PosSemidef) : capRows a t := by
  intro i
  have h := hh.diag_nonneg (i:=i)
  have he := gram_row ha ht i
  dsimp only at he
  rw [Matrix.sub_apply,Matrix.smul_apply,he,gram_diag,scaled_energy a ht,ha,mul_one,
    Complex.real_smul,← Complex.ofReal_mul,← Complex.ofReal_sub] at h
  have ht' := (Complex.nonneg_iff.mp h).1
  rw [Complex.ofReal_re] at ht'
  linarith only [ht']

namespace Optimum

def weights (a : κ → ι → ℂ) (W : Matrix ι ι ℂ) (i : κ) := τ (test a W i)
def rows (a : κ → ι → ℂ) (W : Matrix ι ι ℂ) := scaled a (weights a W)

omit [DecidableEq ι] [DecidableEq κ] [Fintype κ] in
theorem positive (a : κ → ι → ℂ) (W : Matrix ι ι ℂ) (i : κ) : 0 < weights a W i :=
  τ_positive _

omit [DecidableEq κ] in
theorem ceiling (h : Optimum a W) :
    let H := rows a W*(rows a W)ᴴ
    ((26/5:ℝ) • H-H*H).PosSemidef := by
  have he : ((26/5:ℝ) • (1 : Matrix ι ι ℂ) - (rows a W)ᴴ*((rows a W)ᴴ)ᴴ).PosSemidef := by
    rw [conjTranspose_conjTranspose]
    exact spectral_cap h
  simpa only [conjTranspose_conjTranspose] using gram_square he

theorem cap (h : Optimum a W) (ha : ∀ i, energy (a i) = 1) :
    capRows a (weights a W) := gram_rows ha (fun i => (positive _ _ i).le) h.ceiling

end Optimum
end OrdinaryLieb.Cap
