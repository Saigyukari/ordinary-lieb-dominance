module
public import OrdinaryLieb.NewtonWeights

/-! The remaining comparison is scalar. A certificate is chosen once for the whole active type. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m k n p r b q l : ℕ}


variable {μ : m.Partition} {s : ℕ} {f : ℝ → ℝ} {x : ℝ}

def Feasible (b : ℕ) (μ : m.Partition) (f : ℝ → ℝ) :=
  ∀ q l : ℕ, q ≤ b → l ≤ q →
    read b q f ≤ (b.choose q:ℝ) * cost b q l μ * read b l f

def Valid (b : ℕ) (μ : m.Partition) (S : Finset ℕ) :=
  S ⊆ range (width μ) ∧ S.card ≤ b

def Certificate (b : ℕ) (x : ℝ) (μ : m.Partition) :=
  ∃ C : LF, (∀ f, Positive b f → Feasible b μ f → C f ≤ 0) ∧
    ∀ S, Valid b μ S →
      alternating b (rowPoly b b μ S) ≤ baseline b x (rowPoly b b μ S) + C (rowPoly b b μ S)

theorem Certificate.lower (h : Certificate b x μ) {y : ℝ} (hy : 0 ≤ y) (he : y ≤ x) :
    Certificate b y μ := by
  obtain ⟨C,hc,hs⟩ := h
  exact ⟨C,hc,fun S hS => (hs S hS).trans (add_le_add_left
    (baseline_le (row_pos b μ hS.2) hy he) _)⟩

theorem mixed_feasible {y : Ket m (Fin b)} (hy : run (P μ) y=y)
    (hh : height μ < b) (hw : width μ ≤ b) (V : Fin b → Fin b → ℂ) :
    Feasible b μ (mixed y (built V)) := by
  intro q l hb hl
  rw [read_mixed hb,read_mixed (hl.trans hb)]
  exact profile_bound hy hh hw hb hl V

theorem Positive.total {ι : Type*} {S : Finset ι} {w : ι → ℝ} {F : ι → ℝ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i ∈ S, Positive b (F i)) :
    Positive b (∑ i ∈ S, w i • F i) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty,← zero_smul ℝ (basis b)]
    exact .scale (.base le_rfl) le_rfl
  | @insert i S hi ih =>
    rw [sum_insert hi]
    exact .add (.scale (hf i (mem_insert_self ..)) (hw _))
      (ih fun j hj => hf _ (mem_insert_of_mem hj))

theorem Certificate.apply {y : Ket m (Fin b)} (h : Certificate b x μ)
    (hy : run (P μ) y=y) (hh : height μ < b) (hw : width μ ≤ b) (V : Fin b → Fin b → ℂ) :
    alternating b (mixed y (built V)) ≤ baseline b x (mixed y (built V)) := by
  obtain ⟨C,hc,hs⟩ := h
  obtain ⟨k,α,W,ha,hW,_,hS⟩ := mixed_spectrum hh.le hw hy (show Boson (built V) from .sym _)
  let F (ν : (k+b).Partition) (z : ℝ) := charPoly α ν (b+z)
  have he : mixed y (built V) = ∑ ν ∈ activeRows b b α, W ν • F ν := by
    funext z
    simp only [hS,F,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have hf ν (hν : ν ∈ activeRows b b α) :
      ∃ S, Valid b μ S ∧ F ν = rowPoly b b μ S := by
    obtain ⟨S,h₁,h₂,h₃⟩ := mixed_poly ha hh hν
    exact ⟨S,⟨h₁,h₂⟩,funext h₃⟩
  have hp : Positive b (mixed y (built V)) := by
    rw [he]
    refine Positive.total hW fun ν hν => ?_
    obtain ⟨S,hS',he'⟩ := hf ν hν
    rw [he'];exact row_pos b μ hS'.2
  refine le_trans ?_ (add_le_of_nonpos_right (hc _ hp (mixed_feasible hy hh hw V)))
  simp only [he,map_sum,map_smul,smul_eq_mul,← sum_add_distrib]
  refine sum_le_sum fun ν hν => ?_
  obtain ⟨S,hS',he'⟩ := hf ν hν
  rw [he',← mul_add]
  exact mul_le_mul_of_nonneg_left (hs _ hS') (hW _)

theorem test_from_certificate {y : Ket m (Fin b)} (h : Certificate b ((s:ℝ)-1) μ)
    (hy : run (P μ) y=y) (hh : height μ < b) (hw : width μ ≤ b) (V : Fin b → Fin b → ℂ) :
    normTest y (built V) b ≤ normTest y (built V) (-(s:ℝ)) := by
  have e := h.apply hy hh hw V
  rw [alternating,baseline,evalAt_apply,evalAt_apply] at e
  rw [norm_mixed,norm_mixed,show (b:ℝ)-1-b = -1 by ring,show (b:ℝ)-1- -s = b+((s:ℝ)-1) by ring]
  exact e

end OrdinaryLieb.Spectral
