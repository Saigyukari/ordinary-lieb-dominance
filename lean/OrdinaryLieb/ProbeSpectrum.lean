module
public import OrdinaryLieb.OrbitQuadratic

/-! The ordinary spectrum and the cost of the other factor in the
contraction. Each scalar is evaluated on the same symmetric probe. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} [Fintype D] [DecidableEq D] {m k n : ℕ}

variable {α : n.Partition} {y : Ket n D} {f : Ket k D}
def mass (y : Ket n D) (f : Ket k D) (μ : (n+k).Partition) := energy (run (P μ) (tens y f))
def normTest (y : Ket n D) (f : Ket k D) (t : ℝ) := expected y f t / falling t k

theorem mass_sum (y : Ket n D) (f : Ket k D) :
    ∑ μ, mass y f μ = energy y * energy f := by
  unfold mass;rw [energy_sum,energy_tens]

theorem on_filter (hy : run (P α) y=y) (hf : Boson f) :
    run (filterBlock (cut n k) α) (tens y f) = tens y f := by
  rw [filterBlock,run_mul,hf.run y,run_tens,hy]

theorem on_strip (hy : run (P α) y=y) (hf : Boson f) (μ : (n+k).Partition) :
    run (strip (cut n k) α μ) (tens y f) = run (P μ) (tens y f) := by
  rw [strip,run_mul,on_filter hy hf]
theorem off_mass (hy : run (P α) y=y) (hf : Boson f) {μ : (n+k).Partition}
    (he : ¬ Horizontal α μ) : mass y f μ = 0 := by
  rw [mass,← on_strip hy hf,strip_zero _ he,run_zero,ip_zero_iff]
theorem tall_mass {μ : (n+k).Partition} (h : Fintype.card D < height μ) : mass y f μ = 0 := by
  rw [mass,run,act_tall h,zero_mulVec,ip_zero_iff]
theorem expected_sum (hy : run (P α) y=y) (hf : Boson f) (t : ℝ) :
    expected y f t = ∑ μ, charPoly α μ t * mass y f μ := by
  have he : run (jm (cut n k) t) (tens y f) =
      ∑ μ, charPoly α μ t • run (P μ) (tens y f) := by
    conv_lhs =>
      arg 2;rw [← run_one (tens y f),← sum_P (n+k),run_sum]
    rw [run_total]
    refine sum_congr rfl fun μ _ => ?_
    rw [← on_strip hy hf,← run_mul,jm_absorb,run_smul]
  rw [expected,he,ip_sum,Complex.re_sum]
  exact sum_congr rfl fun μ _ => by rw [ip_smulR,run_proj (P_proj _),Complex.re_ofReal_mul,
    Complex.ofReal_re,mass]

theorem norm_sum (hy : run (P α) y=y) (hf : Boson f) (t : ℝ) :
    normTest y f t = ∑ μ, normEigen α μ t * mass y f μ := by
  rw [normTest,expected_sum hy hf,sum_div]
  refine sum_congr rfl fun μ _ => ?_
  rw [normEigen,show n+k-n=k by omega,mul_div_right_comm]

theorem portion_sum (hy : run (P α) y=y) (hf : Boson f) (q : ℕ) :
    ∑ μ, portion α μ q * mass y f μ = normTest y f q / ((n+k).choose k:ℝ) := by
  rw [norm_sum hy hf,sum_div]
  refine sum_congr rfl fun μ _ => ?_
  rw [portion]
  split
  · rw [show n+k-n=k by omega,div_mul_eq_mul_div]
  next hn => rw [off_mass hy hf hn,mul_zero,mul_zero,zero_div]

def ProbeBound (D : Type) [Fintype D] [DecidableEq D] (α : n.Partition)
    (q k : ℕ) (K : ℝ) :=
  ∀ (y : Ket n D) (f : Ket k D), run (P α) y=y → Boson f →
    normTest y f q ≤ K * energy y * energy f

end OrdinaryLieb.Slots
