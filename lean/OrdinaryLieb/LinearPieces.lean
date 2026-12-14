module
public import OrdinaryLieb.RetainedCone

/-! Retain the empty set and all singletons in the positive expansion of the residual moment functional. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d : ℕ} {x t : ℝ} {μ : m.Partition} {S : Finset ℕ}


variable {L : Finset ℕ}

def stretch (b : ℕ) (μ : m.Partition) (S : Finset ℕ) (i : ℕ) :=
  edge b i * invEdge b μ S i - 1

theorem Bounds.stretch_ge (a : Bounds b x μ) (hs : Valid b μ S) (hi : i ∈ tailCols b S.card) :
    Spectral.profile μ i / edge b i ≤ stretch b μ S i := by
  have he := Spectral.edge_pos a.size i
  have hp := a.room (show Spectral.profile μ i ≤ x from a.profile i) i
  have hv := profile_nonneg μ i
  refine le_trans ?_ (sub_le_sub_right ?_ 1 : edge b i * (edge b i - Spectral.profile μ i)⁻¹ - 1 ≤ _)
  · rw [← div_eq_mul_inv,le_sub_iff_add_le,le_div_iff₀ hp,add_mul,div_mul_eq_mul_div,
      div_add' _ _ _ he.ne',div_le_iff₀ he]
    nlinarith only [sq_nonneg (Spectral.profile μ i)]
  exact mul_le_mul_of_nonneg_left (a.invEdge_ge hs hi) he.le

theorem Bounds.stretch_nonneg (a : Bounds b x μ) (hs : Valid b μ S) (hi : i ∈ tailCols b S.card) :
    0 ≤ stretch b μ S i :=
  (div_nonneg (profile_nonneg μ i) (Spectral.edge_pos a.size i).le).trans (a.stretch_ge hs hi)

theorem Bounds.expand_pieces (a : Bounds b x μ) (hs : Valid b μ S) :
    unitRow b μ S = ∑ U ∈ (tailCols b S.card).powerset, (∏ i ∈ U, stretch b μ S i) • piece b S.card U := by
  rw [a.normalized hs]
  funext z
  have he i : 1+(z+1)*invEdge b μ S i =
      stretch b μ S i * branch b z i + (1+branch b z i) := by
    have h := (Spectral.edge_pos a.size i).ne'
    rw [stretch,branch,maxRecip]
    field_simp;ring
  simp only [normalizedPoly,he]
  rw [prod_add (fun i => stretch b μ S i * branch b z i) (fun i => 1+branch b z i),
    mul_sum,Finset.sum_apply]
  exact sum_congr rfl fun U _ => by rw [prod_mul_distrib,Pi.smul_apply,smul_eq_mul,piece,bare];ring

theorem first_parts (f : Finset ℕ → ℝ) (hn : ∀ U ⊆ S, 0 ≤ f U) :
    f ∅ + ∑ i ∈ S, f {i} ≤ ∑ U ∈ S.powerset, f U := by
  let T := S.image fun i => ({i}:Finset ℕ)
  have ht : ∅ ∉ T := by simp [T]
  have hu : insert (∅:Finset ℕ) T ⊆ S.powerset := by
    intro U hU
    rcases mem_insert.mp hU with rfl|hU
    · simp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hU
    exact mem_powerset.mpr (singleton_subset_iff.mpr hi)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hu (fun U hU _ => hn U (mem_powerset.mp hU)))
  rw [sum_insert ht,sum_image (by intro i _ j _ hh;simpa using hh : Set.InjOn (fun i => ({i}:Finset ℕ)) ↑S)]


theorem Bounds.linear_pieces (a : Bounds b x μ) (hs : Valid b μ S) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hL : ∀ l ∈ L, l ≤ b) :
    keep b x t L (normalizedPoly b S.card (maxRecip b)) +
      ∑ i ∈ tailCols b S.card, Spectral.profile μ i / edge b i * keep b x t L (piece b S.card {i}) ≤
        keep b x t L (unitRow b μ S) := by
  rw [a.expand_pieces hs,map_sum]
  simp only [map_smul,smul_eq_mul]
  refine le_trans ?_ (first_parts _ ?_)
  · simp only [prod_empty,one_mul,piece_empty,prod_singleton]
    refine add_le_add_right (sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (a.stretch_ge hs hi) ?_) _
    exact keep_nonneg hL a.nonneg ht ht' (piece_pos a.size hs.2 (singleton_subset_iff.mpr hi))
  intro U hU
  exact mul_nonneg (prod_nonneg fun i hi => a.stretch_nonneg hs (hU hi))
    (keep_nonneg hL a.nonneg ht ht' (piece_pos a.size hs.2 hU))

end OrdinaryLieb.Spectral
