module
public import OrdinaryLieb.ShapeBounds
public import Mathlib.Combinatorics.SetFamily.FourFunctions

/-! Weak paths on the Young lattice. Convolution with the incidence
kernel preserves log-supermodularity by the four functions theorem.
The highest binomial coefficient counts saturated paths. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Chains
open Finset YoungDiagram Young
open scoped Classical FinsetFamily
variable {x y : YoungDiagram}

def weak : ℕ → YoungDiagram → YoungDiagram → ℝ
  | 0, x, y => if x = y then 1 else 0
  | d+1, x, y => ∑ z ∈ Icc x y, weak d x z

theorem weak_nonneg (d : ℕ) (x y : YoungDiagram) : 0 ≤ weak d x y := by
  induction d generalizing y with
  | zero => rw [weak]; split <;> norm_num
  | succ d ih => rw [weak]; exact sum_nonneg fun z _ => ih z

theorem weak_modular (d : ℕ) (x y u v : YoungDiagram) :
    weak d x y * weak d u v ≤ weak d (x ⊓ u) (y ⊓ v) * weak d (x ⊔ u) (y ⊔ v) := by
  induction d generalizing x y u v with
  | zero =>
    by_cases h : x = y ∧ u = v
    · rw [h.1,h.2]
      simp [weak]
    have he : weak 0 x y * weak 0 u v = 0 := by
      simp only [weak]
      split <;> split <;> simp_all
    rw [he]
    exact mul_nonneg (weak_nonneg ..) (weak_nonneg ..)
  | succ d ih =>
    simp only [weak]
    refine (four_functions_theorem (weak d x) (weak d u) (weak d (x ⊓ u))
      (weak d (x ⊔ u)) (weak_nonneg _ _) (weak_nonneg _ _) (weak_nonneg _ _)
      (weak_nonneg _ _) (fun a b => ih x a u b) (Icc x y) (Icc u v)).trans ?_
    apply mul_le_mul _ _ (sum_nonneg fun _ _ => weak_nonneg ..)
      (sum_nonneg fun _ _ => weak_nonneg ..)
    · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => weak_nonneg ..)
      intro z hz
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_infs.mp hz
      simp only [mem_Icc] at *
      exact ⟨inf_le_inf ha.1 hb.1,inf_le_inf ha.2 hb.2⟩
    · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => weak_nonneg ..)
      intro z hz
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_sups.mp hz
      simp only [mem_Icc] at *
      exact ⟨sup_le_sup ha.1 hb.1,sup_le_sup ha.2 hb.2⟩

theorem rank_lt (h : x < y) : x.card < y.card :=
  card_lt_card (show x.cells ⊂ y.cells from ⟨h.le,fun he => h.not_ge he⟩)

theorem rank_le (h : x ≤ y) : x.card ≤ y.card :=
  card_le_card (show x.cells ⊆ y.cells from h)

theorem rank_eq (h : x ≤ y) (he : y.card ≤ x.card) : x = y :=
  h.eq_or_lt.resolve_right fun hl => (rank_lt hl).not_ge he

def strict : ℕ → YoungDiagram → YoungDiagram → ℝ
  | 0, x, y => if x = y then 1 else 0
  | d+1, x, y => ∑ z ∈ Ico x y, strict d x z

theorem strict_zero {k : ℕ} (h : y.card < x.card+k) : strict k x y = 0 := by
  induction k generalizing y with
  | zero =>
    rw [strict,ite_eq_right]
    intro he
    rw [he] at h
    omega
  | succ k ih =>
    rw [strict]
    refine sum_eq_zero fun z hz => ih ?_
    have ht := rank_lt (mem_Ico.mp hz).2
    omega

theorem expand (d N : ℕ) (h : x ≤ y) (hN : y.card ≤ x.card+N) :
    weak d x y = ∑ k ∈ range (N+1), (d.choose k : ℝ)*strict k x y := by
  induction d generalizing y N with
  | zero =>
    rw [sum_range_succ']
    simp [weak,strict,Nat.choose_eq_zero_of_lt (Nat.zero_lt_succ _)]
  | succ d ih =>
    rw [weak,← sum_Ico_add_eq_sum_Icc h,ih N h hN]
    cases N with
    | zero =>
      rw [rank_eq h hN]
      simp
    | succ N =>
      have he (z : YoungDiagram) (hz : z ∈ Ico x y) :
          weak d x z = ∑ k ∈ range (N+1), (d.choose k : ℝ)*strict k x z := by
        obtain ⟨hv,hw⟩ := mem_Ico.mp hz
        exact ih N hv (by have := rank_lt hw; omega)
      rw [sum_congr rfl he,sum_comm,sum_range_succ'
        (fun k => (d.choose k : ℝ)*strict k x y),sum_range_succ'
          (fun k => ((d+1).choose k : ℝ)*strict k x y)]
      simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,← add_assoc]
      rw [add_left_inj,← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      rw [← mul_sum,← strict,Nat.choose_succ_succ,Nat.cast_add,add_mul]


theorem strict_paths {m n : ℕ} (ν : m.Partition) (Λ : n.Partition) (h : m ≤ n) :
    strict (n-m) (ofPartition ν) (ofPartition Λ) = (paths ν Λ:ℝ) := by
  induction h with
  | refl => simp [strict,paths_self,ofPartition_injective.eq_iff]
  | @step k hk ih =>
    rw [paths_step ν Λ hk,Nat.cast_sum,Nat.succ_sub hk,strict]
    let F := (parents Λ).filter fun τ => ofPartition ν ≤ ofPartition τ
    have hef : (∑ τ ∈ F, (paths ν τ:ℝ)) = ∑ τ ∈ parents Λ, (paths ν τ:ℝ) := by
      apply sum_subset (filter_subset _ _)
      intro τ hτ hs
      have hz : paths ν τ = 0 := by
        by_contra ha
        exact hs (mem_filter.mpr ⟨hτ,path_inclusion hk ha⟩)
      rw [hz,Nat.cast_zero]
    rw [← hef]
    symm
    apply sum_of_injOn ofPartition ofPartition_injective.injOn
    · intro τ hτ
      obtain ⟨ha,hb⟩ := mem_filter.mp hτ
      refine mem_Ico.mpr ⟨hb,lt_of_le_of_ne (mem_parents.mp ha) ?_⟩
      intro he
      have := congrArg YoungDiagram.card he
      simp at this
    · intro z hz he
      obtain ⟨ha,hb⟩ := mem_Ico.mp hz
      have hc := rank_lt hb
      rw [card_ofPartition] at hc
      apply strict_zero
      rw [card_ofPartition]
      by_contra! hf
      have ht : z.card = k := by omega
      exact he ⟨z.toPartition ht,
        mem_filter.mpr ⟨mem_parents.mpr (by rw [ofPartition_toPartition]; exact hb.le),
          by rw [ofPartition_toPartition]; exact ha⟩,ofPartition_toPartition ht⟩
    exact fun τ _ => (ih τ).symm

end OrdinaryLieb.Chains
