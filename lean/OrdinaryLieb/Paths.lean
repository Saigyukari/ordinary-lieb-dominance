module
public import OrdinaryLieb.Branching

/-! Path composition, Plancherel coherence, and squared skew dimensions.
These arguments use only character restriction and orthogonality. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Young
open TauCeti Equiv Module Finset YoungDiagram
open scoped Classical
variable {n m r : ℕ}

theorem expansion_pair (a : n.Partition → ℂ) (ν : n.Partition) :
    (∑ g, (∑ μ, a μ * X μ g) * X ν g) = a ν * (n.factorial : ℂ) := by
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, X_pair]
  simp [mul_ite]

theorem expansion_unique {a b : n.Partition → ℂ}
    (h : ∀ g, (∑ μ, a μ * X μ g) = ∑ μ, b μ * X μ g) (ν : n.Partition) :
    a ν = b ν := by
  apply mul_right_cancel₀ (show (n.factorial:ℂ) ≠ 0 by exact_mod_cast n.factorial_ne_zero)
  rw [← expansion_pair,← expansion_pair]
  simp_rw [h]

theorem expansion_square (a b : n.Partition → ℂ) :
    (∑ g, (∑ μ, a μ * X μ g) * ∑ ν, b ν * X ν g) =
    (n.factorial : ℂ) * ∑ ν, a ν * b ν := by
  let v := fun g => ∑ μ, a μ * X μ g
  change (∑ g, v g * _) = _
  simp_rw [mul_sum, mul_left_comm (v _) (b _)]
  rw [sum_comm]
  simp_rw [← mul_sum, show ∀ ν, ∑ g, v g * X ν g = a ν * (n.factorial:ℂ) from
    expansion_pair a]
  rw [mul_sum]
  exact sum_congr rfl fun ν _ => by ring

theorem paths_comp (h : m ≤ r) (h' : r ≤ n) (ν : m.Partition) (μ : n.Partition) :
    paths ν μ = ∑ τ : r.Partition, paths ν τ * paths τ μ := by
  suffices (paths ν μ : ℂ) = ∑ τ : r.Partition, (paths ν τ : ℂ) * paths τ μ by
    exact_mod_cast this
  apply expansion_unique (a := fun ν => (paths ν μ : ℂ))
    (b := fun ν => ∑ τ : r.Partition, (paths ν τ : ℂ) * paths τ μ)
  intro g
  obtain ⟨σ,hσ⟩ := exists_lift h g
  obtain ⟨π,hπ⟩ := exists_lift h' σ
  rw [← restriction (h.trans h') μ (hπ.trans hσ), restriction h' μ hπ]
  simp_rw [fun τ => restriction h τ hσ, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem paths_first (ν : m.Partition) (μ : n.Partition) (h : m < n) :
    paths ν μ = ∑ τ ∈ children ν, paths τ μ := by
  rw [paths_comp (Nat.le_succ m) h]
  simp only [paths_one, mem_parents, ite_mul, one_mul, zero_mul, children, sum_filter]

theorem shape_sum {R : Type*} [AddCommMonoid R] (f : (Perm (Fin n) → ℂ) → R) :
    (∑ μ : n.Partition, f (X μ)) = ∑ χ ∈ table (Perm (Fin n)), f χ := by
  rw [← sum_coe_sort (table (Perm (Fin n))) f]
  exact (shapeEquiv n).sum_comp (fun χ => f χ.val)

theorem regular_shapes (g : Perm (Fin n)) :
    ∑ μ : n.Partition, (degree μ : ℂ) * X μ g =
    if g = 1 then (n.factorial : ℂ) else 0 := by
  have e := shape_sum (n := n) (fun χ => χ 1 * χ g)
  simp only [X_one,table_sum,Fintype.card_perm,Fintype.card_fin] at e
  exact e

theorem degree_squares (n : ℕ) : ∑ μ : n.Partition, (degree μ)^2 = n.factorial := by
  have he := regular_shapes (1 : Perm (Fin n))
  simp only [ite_true, X_one, ← sq] at he
  exact_mod_cast he

theorem degree_growth (h : m ≤ n) (ν : m.Partition) :
    (∑ μ : n.Partition, degree μ * paths ν μ) * m.factorial = degree ν * n.factorial := by
  let a := fun τ : m.Partition => ∑ μ : n.Partition, (degree μ : ℂ) * paths τ μ
  have he (g : Perm (Fin m)) : (∑ τ, a τ * X τ g) =
      if g = 1 then (n.factorial:ℂ) else 0 := by
    obtain ⟨σ,hσ⟩ := exists_lift h g
    have eq : σ = 1 ↔ g = 1 := by
      rw [← Perm.cycleType_eq_zero, ← Perm.cycleType_eq_zero, hσ]
    simp only [← eq, ← regular_shapes σ]
    simp only [a, sum_mul, mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum, ← restriction h _ hσ]
  have e := (expansion_pair a ν).symm
  simp_rw [he, ite_mul,zero_mul] at e
  simp only [sum_ite_eq',mem_univ,ite_true,X_one] at e
  dsimp only [a] at e
  rw [mul_comm (n.factorial:ℂ)] at e
  exact_mod_cast e

theorem degree_children (ν : n.Partition) :
    ∑ μ ∈ children ν, degree μ = (n+1) * degree ν := by
  have e := degree_growth (Nat.le_succ n) ν
  simp only [paths_one, mem_parents, mul_ite, mul_one, mul_zero, Nat.factorial_succ,
    ← mul_assoc] at e
  rw [children, sum_filter, mul_comm (n+1)]
  exact Nat.eq_of_mul_eq_mul_right n.factorial_pos e

/-- Sum over common intermediates in two growth bridges. -/
def overlap (m : ℕ) (μ κ : n.Partition) : ℕ :=
  ∑ ν : m.Partition, paths ν μ * paths ν κ

def squares (m : ℕ) (μ : n.Partition) : ℕ :=
  ∑ ν : m.Partition, paths ν μ ^ 2

theorem overlap_paths (h : m ≤ n) (μ κ : n.Partition)
    (e : Perm (Fin m) → Perm (Fin n)) (he : ∀ g, (e g).cycleType = g.cycleType) :
    ∑ g, X μ (e g) * X κ (e g) = (m.factorial : ℂ) * overlap m μ κ := by
  simp_rw [fun g => restriction h μ (he g),fun g => restriction h κ (he g)]
  simp only [overlap, Nat.cast_sum, Nat.cast_mul]
  exact expansion_square _ _

theorem square_paths (h : m ≤ n) (μ : n.Partition)
    (e : Perm (Fin m) → Perm (Fin n)) (he : ∀ g, (e g).cycleType = g.cycleType) :
    ∑ g, X μ (e g) ^ 2 = (m.factorial : ℂ) * squares m μ := by
  simp only [squares, sq, overlap_paths h μ μ e he, overlap]

end OrdinaryLieb.Young
