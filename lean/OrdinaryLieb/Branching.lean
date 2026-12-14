module
public import OrdinaryLieb.Specht
public import TauCeti.GroupTheory.Perm.SumCongr
public import TauCeti.RepresentationTheory.Symmetric.Specht.MurnaghanNakayama
public import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

/-! The Young graph and restriction. An edge means actual inclusion of
diagrams differing by one box. The multiplicity in an arbitrary restriction
is the number of paths in this graph, defined by the downward recursion. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Young
open TauCeti Equiv Module Finset YoungDiagram
open scoped Classical
variable {n m r : ℕ}

def degree (μ : n.Partition) : ℕ := finrank ℂ (spechtModuleℂ μ)

theorem degree_pos (μ : n.Partition) : 0 < degree μ := finrank_pos

@[simp] theorem X_one (μ : n.Partition) : X μ 1 = (degree μ : ℂ) := by
  rw [X_char,Representation.char_one]
  rfl

theorem X_conj (μ : n.Partition) {g h : Perm (Fin n)}
    (he : g.cycleType = h.cycleType) : X μ g = X μ h := by
  rw [X_eq, X_eq, spechtChar_eq_of_isConj μ (Perm.isConj_iff_cycleType_eq.mpr he)]

theorem X_inv (μ : n.Partition) (g : Perm (Fin n)) : X μ g⁻¹ = X μ g :=
  simple_inv (simple μ) g

theorem X_pair (μ ν : n.Partition) :
    ∑ g, X μ g * X ν g = if μ = ν then (n.factorial : ℂ) else 0 := by
  have h := simple_pair (simple μ) (simple ν)
  simp only [X_inv, X_injective.eq_iff, Fintype.card_perm,Fintype.card_fin] at h
  exact h

def parents (μ : (n+1).Partition) : Finset n.Partition :=
  univ.filter fun ν => ofPartition ν ≤ ofPartition μ

def children (ν : n.Partition) : Finset (n+1).Partition :=
  univ.filter fun μ => ofPartition ν ≤ ofPartition μ

@[simp] theorem mem_parents {μ : (n+1).Partition} {ν : n.Partition} :
    ν ∈ parents μ ↔ ofPartition ν ≤ ofPartition μ := by simp [parents]

@[simp] theorem mem_children {μ : (n+1).Partition} {ν : n.Partition} :
    μ ∈ children ν ↔ ofPartition ν ≤ ofPartition μ := by simp [children]

theorem corner {μ : (n+1).Partition} {ν : n.Partition} (h : ν ∈ parents μ) :
    ∃ c, (ofPartition μ).IsCorner c ∧ (ofPartition μ).erase c = ofPartition ν :=
  exists_isCorner_erase_eq_of_le (mem_parents.mp h) (by simp)

theorem depth_one {μ : (n+1).Partition} {ν : n.Partition} :
    (ofPartition μ).IsRimHook (ofPartition ν) ↔ ofPartition ν ≤ ofPartition μ := by
  refine ⟨fun h => h.le,fun h => ?_⟩
  obtain ⟨c,hc,he⟩ := corner (mem_parents.mpr h)
  rw [← he]
  exact hc.isRimHook_erase

theorem depth_one_height {μ : (n+1).Partition} {ν : n.Partition}
    (h : ν ∈ parents μ) : (ofPartition μ).rimHookHeight (ofPartition ν) = 0 := by
  obtain ⟨c,hc,he⟩ := corner h
  rw [← he, hc.rimHookHeight_erase]

def liftPerm (g : Perm (Fin n)) : Perm (Fin (n+1)) := g.finSumPerm (1 : Perm (Fin 1))

theorem lift_parts (g : Perm (Fin n)) :
    (liftPerm g).partition.parts = 1 ::ₘ g.partition.parts := by
  rw [liftPerm, Perm.parts_partition_finSumPerm, Perm.parts_partition_one, Fintype.card_fin 1,
    Multiset.replicate_one,add_comm, Multiset.singleton_add]

@[simp] theorem lift_cycleType (g : Perm (Fin n)) :
    (liftPerm g).cycleType = g.cycleType := by
  rw [← Perm.filter_parts_partition_eq_cycleType, lift_parts,Multiset.filter_cons_of_neg _ (by decide),Perm.filter_parts_partition_eq_cycleType]

theorem X_step (μ : (n+1).Partition) (g : Perm (Fin n)) :
    X μ (liftPerm g) = ∑ ν ∈ parents μ, X ν g := by
  rw [X_eq, spechtChar_eq_sum_rimHook μ _ _ (lift_parts g),Int.cast_sum]
  simp_rw [depth_one]
  apply sum_congr rfl
  intro ν hν
  rw [depth_one_height (show ν ∈ parents μ from hν),pow_zero,one_mul,X_eq]

theorem degree_step (μ : (n+1).Partition) : degree μ = ∑ ν ∈ parents μ, degree ν := by
  have e := X_step μ 1
  simp only [liftPerm,Perm.finSumPerm_one,X_one] at e
  exact_mod_cast e

/-- Number of saturated paths, with the empty path counted once. -/
def paths (ν : m.Partition) : {n : ℕ} → n.Partition → ℕ
  | 0, μ => if ofPartition ν = ofPartition μ then 1 else 0
  | k+1, μ => if m = k+1 then
      if ofPartition ν = ofPartition μ then 1 else 0
    else ∑ τ ∈ parents μ, paths ν τ

@[simp] theorem paths_self (ν μ : n.Partition) :
    paths ν μ = if ν = μ then 1 else 0 := by
  cases n <;> rw [paths] <;> simp [ofPartition_injective.eq_iff]

theorem paths_step (ν : m.Partition) (μ : (n+1).Partition) (h : m ≤ n) :
    paths ν μ = ∑ τ ∈ parents μ, paths ν τ := by
  rw [paths, ite_eq_right (by omega : m ≠ n+1)]

theorem paths_one (ν : n.Partition) (μ : (n+1).Partition) :
    paths ν μ = if ν ∈ parents μ then 1 else 0 := by
  rw [paths_step ν μ le_rfl]
  simp [paths_self]

theorem exists_lift (h : m ≤ n) (g : Perm (Fin m)) :
    ∃ σ : Perm (Fin n), σ.cycleType = g.cycleType := by
  induction h with
  | refl => exact ⟨g,rfl⟩
  | step _ ih =>
    obtain ⟨σ,hσ⟩ := ih
    exact ⟨liftPerm σ, (lift_cycleType σ).trans hσ⟩

theorem restriction (h : m ≤ n) (μ : n.Partition) {g : Perm (Fin m)}
    {σ : Perm (Fin n)} (he : σ.cycleType = g.cycleType) :
    X μ σ = ∑ ν : m.Partition, (paths ν μ : ℂ) * X ν g := by
  induction h with
  | refl =>
    rw [X_conj μ he]
    simp [paths_self]
  | @step k hk ih =>
    obtain ⟨σ',hσ'⟩ := exists_lift hk g
    rw [X_conj μ (he.trans ((lift_cycleType σ').trans hσ').symm), X_step]
    simp_rw [fun τ => ih τ hσ',fun ν => paths_step ν μ hk, Nat.cast_sum, sum_mul]
    rw [sum_comm]

theorem degree_paths (h : m ≤ n) (μ : n.Partition) :
    degree μ = ∑ ν : m.Partition, paths ν μ * degree ν := by
  have he := restriction h μ (g := 1) (σ := 1) (by simp)
  simp only [X_one] at he
  exact_mod_cast he

end OrdinaryLieb.Young
