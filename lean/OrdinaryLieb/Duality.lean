module
public import OrdinaryLieb.Isometry

/-! The small–large duality as equalities of transition probabilities
on *all partitions*. Both directions are finite graph walks, followed
in the growth case by a convergent infinite sum over the random order. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Young
open TauCeti Equiv Module Finset Growth
open scoped Classical
variable {m n : ℕ} {u : ℝ}

def q (u : ℝ) (μ ν : n.Partition) : ℝ := eval μ (Q u (indicatorRep (S ν)))

theorem q_complex (μ ν : n.Partition) (u : ℝ) :
    (q u μ ν : ℂ) = kernel u (X μ) (X ν) := by
  rw [X_char,X_char,kernel_rep]
  rfl

theorem q_nonneg (μ ν : n.Partition) (hu : 0 ≤ u) (hu' : u ≤ 1) : 0 ≤ q u μ ν :=
  Q_nonneg _ _ hu hu'

theorem q_total (μ : n.Partition) (u : ℝ) : ∑ ν, q u μ ν = 1 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,q_complex,Complex.ofReal_one]
  rw [shape_sum (fun χ => kernel u (X μ) χ),kernel_total (simple μ)]

theorem q_reversible (μ ν : n.Partition) (u : ℝ) :
    pl μ * q u μ ν = pl ν * q u ν μ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_mul,q_complex,q_complex,pl_weight,pl_weight,
    kernel_reversible]

theorem q_semigroup (μ ν : n.Partition) (u v : ℝ) :
    ∑ τ, q u μ τ * q v τ ν = q (u*v) μ ν := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,q_complex]
  rw [shape_sum (fun χ => kernel u (X μ) χ * kernel v χ (X ν)),kernel_mul (simple μ)]

theorem q_dilution (μ : n.Partition) (u : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    ∑ ν, (q u μ ν : ℂ) * value (X ν) A = value (X μ) (dilute u A) := by
  simp_rw [q_complex]
  rw [shape_sum (fun χ => kernel u (X μ) χ * value χ A), kernel_immanant (simple μ)]

theorem q_return (μ : n.Partition) (u : ℝ) :
    q u μ μ / pl μ = returns (S μ) u := by
  rw [q, eval, Q_diagonal, ← pl_rep, mul_div_cancel_left₀ _ (pl_pos μ).ne']

theorem q_return_paths (μ : n.Partition) (u : ℝ) :
    q u μ μ / pl μ = ∑ m ∈ range (n+1), keepProb n u m * R μ m := by
  rw [q_return,returns_binomial]

theorem grow_fixed (h : n ≤ m) (μ ν : n.Partition) :
    (∑ τ : m.Partition, up μ τ * down τ ν) =
    eval μ (adj n m (cut n (indicatorRep (S ν)))) := by
  rw [← eval_up h]
  apply sum_congr rfl
  intro τ _
  rw [← eval_down h]
  simp [indicator]

theorem shrink_fixed (h : m ≤ n) (μ ν : n.Partition) :
    (∑ τ : m.Partition, down μ τ * up τ ν) =
    eval μ (cut m (adj m n (indicatorRep (S ν)))) := by
  rw [← eval_down h]
  apply sum_congr rfl
  intro τ _
  rw [← eval_up h]
  simp [indicator]

/-- Bernoulli thinning of the order, followed by regrowth. -/
theorem q_shrink (μ ν : n.Partition) (u : ℝ) :
    (∑ m ∈ range (n+1), keepProb n u m *
      ∑ τ : m.Partition, down μ τ * up τ ν) = q u μ ν := by
  let f := indicatorRep (S ν)
  calc
    _ = ∑ m ∈ range (n+1), keepProb n u m * eval μ (cut m (adj m n f)) := by
      apply sum_congr rfl
      intro m hm
      rw [shrink_fixed (Nat.le_of_lt_succ (mem_range.mp hm))]
    _ = q u μ ν := by
      simp_rw [eval_def,mul_sum,← mul_assoc]
      rw [sum_comm,q,eval_def]
      apply sum_congr rfl
      intro c hc
      rw [← sum_mul,deletion_identity hc]

/-- Negative-binomial growth to order n+r, followed by restriction.
The statement includes convergence even for parameters arbitrarily close to zero. -/
theorem q_grow (μ ν : n.Partition) (hu : 0 < u) (hu' : u ≤ 1) :
    HasSum (fun r => growProb n u r *
      ∑ τ : (r+n).Partition, up μ τ * down τ ν) (q u μ ν) := by
  let f := indicatorRep (S ν)
  have he := hasSum_sum (s := level n)
    (f := fun c r => (growProb n u r * adj n (r+n) (cut n f) c) * psi μ c)
    (a := fun c => Q u f c * psi μ c)
    (fun c hc => (growth_identity hc hu hu' f).mul_right (psi μ c))
  refine he.congr_fun ?_
  intro r
  rw [grow_fixed (Nat.le_add_left n r),eval_def, mul_sum]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

end OrdinaryLieb.Young
