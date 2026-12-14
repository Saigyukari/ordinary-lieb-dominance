module
public import LiebFurther.Deletion

/-! Increments of the normalized immanant have an exact, nonnegative
variance budget along every intermediate sequence of scales. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Noise
open Finset Equiv
variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (Perm ι) V) {A : Matrix ι ι ℂ} {u v w : ℝ}

def cost (A : Matrix ι ι ℂ) (u v : ℝ) (s : Finset ι) :=
  ∑ t, bridge A u v s t * (relative ρ A v t - relative ρ A (u*v) s)^2

theorem cost_nonneg (ha : Correlation A)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) (s : Finset ι) :
    0 ≤ cost ρ A u v s :=
  sum_nonneg fun t _ => mul_nonneg (bridge_nonneg ha hu hu' hv hv' s t) (sq_nonneg _)

theorem cost_eq (ha : Correlation A)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) (s : Finset ι) :
    cost ρ A u v s = ∑ t, bridge A u v s t * (relative ρ A v t)^2 -
      (relative ρ A (u*v) s)^2 := by
  let r := relative ρ A (u*v) s
  have e (t) : bridge A u v s t * (relative ρ A v t - relative ρ A (u*v) s)^2 =
      bridge A u v s t * (relative ρ A v t)^2 -
      bridge A u v s t * relative ρ A v t * (2*r) + bridge A u v s t * r^2 := by
    unfold r
    ring
  unfold cost
  simp_rw [e]
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,
    bridge_total ha hu hu' hv hv',← relative_harmonic ρ ha u hv hv']
  unfold r
  ring

theorem cost_add (ha : Correlation A)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (s : Finset ι) :
    cost ρ A (u*v) w s = cost ρ A u (v*w) s +
      ∑ t, bridge A u (v*w) s t * cost ρ A v w t := by
  rw [cost_eq ρ ha (mul_nonneg hu hv) ((mul_le_of_le_one_left hv hu').trans hv') hw hw',
    cost_eq ρ ha hu hu' (mul_nonneg hv hw) ((mul_le_of_le_one_left hw hv').trans hw')]
  simp only [cost_eq ρ ha hv hv' hw hw',mul_sub,mul_sum,sum_sub_distrib,
    ← mul_assoc]
  rw [sum_comm (γ := Finset ι)]
  simp_rw [← sum_mul,bridge_compose ha u hv hv' hw hw']
  ring

theorem relative_nonneg [FiniteDimensional ℂ V] [Nontrivial V] [ρ.IsIrreducible]
    (ha : Correlation A) (hv : 0 ≤ v) (hv' : v ≤ 1) (s : Finset ι) :
    0 ≤ relative ρ A v s :=
  div_nonneg (Complex.re_le_re (immanant_nonneg ρ (keep_corr (dilute_corr ha hv hv') s).psd))
    (mass_pos ha hv hv' _).le

theorem cost_cap [FiniteDimensional ℂ V] [Nontrivial V] [ρ.IsIrreducible]
    (ha : Correlation A) (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (s : Finset ι) :
    cost ρ A u v s ≤ relative ρ A (u*v) s * (1-relative ρ A (u*v) s) := by
  rw [cost_eq ρ ha hu hu' hv hv',mul_sub,mul_one,← sq]
  refine sub_le_sub ?_ le_rfl
  rw [relative_harmonic ρ ha u hv hv']
  apply sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_left _ (bridge_nonneg ha hu hu' hv hv' _ _)
  rw [sq]
  exact mul_le_of_le_one_right (relative_nonneg ρ ha hv hv' t) (relative_bound ρ ha hv hv' t)

end OrdinaryLieb.Noise
