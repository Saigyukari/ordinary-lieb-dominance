module
public import OrdinaryLieb.DualMax

/-! Directional optimality in the positive cone, without an appeal to
a multiplier theorem or a rank assumption. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Cap
open Real Finset Matrix ComplexConjugate Gauss Filter Topology
open scoped ComplexOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ] {a : κ → ι → ℂ} {W : Matrix ι ι ℂ}

def gain (a : κ → ι → ℂ) (W H : Matrix ι ι ℂ) :=
  (∑ i, τ (test a W i)*test a H i)-26/5*(trace H).re

theorem obj_deriv (a : κ → ι → ℂ) (W H : Matrix ι ι ℂ) :
    HasDerivAt (fun r : ℝ => objective a (W+r • H)) (gain a W H) 0 := by
  have he (i : κ) : HasDerivAt (fun r : ℝ => φ (test a (W+r • H) i))
      (τ (test a W i)*test a H i) 0 := by
    simp_rw [test_add,test_smul]
    have h := ((hasDerivAt_id' (0:ℝ)).mul_const (test a H i)).const_add (test a W i)
    simpa [Function.comp_def] using
      (φ_deriv (test a W i+(0:ℝ)*test a H i)).comp (0:ℝ) h
  have ht : HasDerivAt (fun r : ℝ => 26/5*(trace (W+r • H)).re)
      (26/5*(trace H).re) 0 := by
    simpa [trace_add,trace_smul] using
      ((((hasDerivAt_id' (0:ℝ)).mul_const (trace H).re).const_add (trace W).re).const_mul (26/5))
  exact (HasDerivAt.fun_sum (fun i (_ : i ∈ univ) => he i)).sub ht

structure Optimum (a : κ → ι → ℂ) (W : Matrix ι ι ℂ) : Prop where
  psd : W.PosSemidef
  best : ∀ C : Matrix ι ι ℂ, C.PosSemidef → objective a C ≤ objective a W

namespace Optimum

theorem nonpositive (h : Optimum a W) {H : Matrix ι ι ℂ} (hh : H.PosSemidef) :
    gain a W H ≤ 0 := by
  apply right_deriv (obj_deriv a W H)
  intro u hu
  simpa only [zero_smul,add_zero] using h.best _ (h.psd.add (hh.smul hu.le))

theorem balance (h : Optimum a W) :
    ∑ i, τ (test a W i)*test a W i = 26/5*(trace W).re := by
  have hl : IsLocalMax (fun r : ℝ => objective a (W+r • W)) 0 := by
    filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with r hr
    have he : W+r • W = (1+r) • W := by rw [add_smul,one_smul]
    show objective a (W+r • W) ≤ objective a (W+(0:ℝ) • W)
    rw [zero_smul,add_zero,he]
    exact h.best _ (h.psd.smul (by linarith))
  exact sub_eq_zero.mp (hl.hasDerivAt_eq_zero (obj_deriv a W W))

theorem directional (h : Optimum a W) (x : ι → ℂ) :
    (∑ i, τ (test a W i)*‖lin (a i) x‖^2) ≤ 26/5*energy x := by
  have hh := h.nonpositive (posSemidef_vecMulVec_self_star x)
  simp only [gain,test_rank_one,trace_vecMulVec,aa_star,Complex.ofReal_re] at hh
  exact sub_nonpos.mp hh

end Optimum

def roots (t : κ → ℝ) (i : κ) := (√(t i):ℂ)
def scaled (a : κ → ι → ℂ) (t : κ → ℝ) : Matrix κ ι ℂ :=
  Matrix.of fun i j => roots t i*a i j

omit [Fintype κ] in
theorem scaled_energy (a : κ → ι → ℂ) {t : κ → ℝ} (ht : ∀ i, 0 ≤ t i) (i : κ) :
    energy (scaled a t i) = t i*energy (a i) := by
  simp [scaled,energy,roots,mul_pow,Real.norm_of_nonneg (sqrt_nonneg _),
    sq_sqrt (ht i),mul_sum]

theorem scaled_action (a : κ → ι → ℂ) {t : κ → ℝ} (ht : ∀ i, 0 ≤ t i) (x : ι → ℂ) :
    energy (scaled a t *ᵥ x) = ∑ i, t i*‖lin (a i) x‖^2 := by
  have he (i : κ) : (scaled a t *ᵥ x) i = roots t i*lin (a i) x := by
    simp [scaled,mulVec,dotProduct,lin,mul_assoc,mul_sum]
  simp [energy,he,roots,mul_pow,Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt (ht _)]

theorem spectral_cap [DecidableEq ι] (h : Optimum a W) :
    let b := scaled a (fun i => τ (test a W i))
    ((26/5:ℝ) • (1 : Matrix ι ι ℂ)-bᴴ*b).PosSemidef := by
  let t i := τ (test a W i)
  let b := scaled a t
  apply posSemidef_iff_dotProduct_mulVec_of_complex.mpr
  intro x
  rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,← mulVec_mulVec,
    dotProduct_mulVec _ bᴴ,← star_mulVec,Walk.dot_sq,Walk.dot_sq,Complex.real_smul,
    ← Complex.ofReal_mul,← Complex.ofReal_sub]
  have he := scaled_action a (t:=t) (fun i => (τ_positive _).le) x
  exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (he.le.trans (h.directional x)),rfl⟩

end OrdinaryLieb.Cap
