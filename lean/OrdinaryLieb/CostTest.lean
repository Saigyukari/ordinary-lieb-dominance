module
public import OrdinaryLieb.Reference

/-! Tests use only rational operations once their inputs are fixed.
The short test uses just the first majorant. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Tilt
open Envelope Envelope.Profile Set
variable {p : Profile} {a b K N M A U k : ℝ}

def ready (p : Profile) (a b K N M : ℝ) : Prop :=
  0 < K ∧ 0 < M ∧ b/H₀ p^2*M^2 < 1 ∧ (curve a b (H₀ p) K N).X M < N ∧
  (b = 0 ∨ K*((curve a b (H₀ p) K N).X M*(p.slope/H₀ p)) ≤ K-1)

def shortTest (p : Profile) (A U k K N M : ℝ) : Prop :=
  let c := startCurve p K N
  ready p p.a p.b K N M ∧ 0 < c.average 0 M ∧ A ≤ c.X M^2 ∧ U*N^2 ≤ c.X M^2 ∧
    baseUp c M+contribution c 0 M ≤ k*c.X M^2

def longTest (p : Profile) (A U k K N M : ℝ) : Prop :=
  let c := startCurve p K N
  let f := endCurve p K N
  let v := joinPoint p K
  ready p p.a p.b K N v ∧ ready p p.A p.B K N M ∧ v ≤ M ∧ 0 < c.average 0 v ∧
    0 < f.average v M ∧ A ≤ f.X M^2 ∧ U*N^2 ≤ f.X M^2 ∧
    baseUp f M+contribution c 0 v+contribution f v M ≤ k*f.X M^2

theorem ready.piece (h : ready p a b K N M) (u : Majorant p a b) :
    Piece p a b (H₀ p) K N M :=
  ⟨u,h.1,h.2.1.le,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩

theorem short (d : Valid p) (e : shortTest p A U k K N M) : Reference p A U k := by
  obtain ⟨hR,ha,hA,hU,hk⟩ := e
  have q := hR.piece (first d)
  have hc := q.good (zero_area d)
  refine ⟨N,_,hc.N,hc.x_pos hR.2.1,hA,hU,?_⟩
  intro n h t s
  refine ⟨q.sample s ⟨q.endpt,le_rfl⟩,(q.start s ha).trans ?_⟩
  have ht := mul_le_mul_of_nonneg_left ((add_le_add (baseBound hc) le_rfl).trans hk) (sq_nonneg t)
  exact ht.trans_eq (by unfold startCurve; ring)

theorem long (d : Valid p) (e : longTest p A U k K N M) : Reference p A U k := by
  obtain ⟨hL,hR,hl,ha,hb,hA,hU,hk⟩ := e
  have q₁ := hL.piece (first d)
  have q₂ := hR.piece (second d)
  have hc := q₂.good (zero_area d)
  refine ⟨N,_,hc.N,hc.x_pos hR.2.1,hA,hU,?_⟩
  intro n h t s
  refine ⟨q₂.sample s ⟨q₂.endpt,le_rfl⟩,?_⟩
  have h₁ := q₁.start s ha
  have h₂ := q₂.cost s ⟨q₁.endpt,hl⟩ hb
  obtain ⟨hX,hB⟩ := at_join d K N
  dsimp only [startCurve,endCurve] at hX hB hk
  dsimp only at h₁ h₂
  rw [hX,hB] at h₁
  have ht := mul_le_mul_of_nonneg_left
    ((add_le_add (add_le_add (baseBound hc) le_rfl) le_rfl).trans hk) (sq_nonneg t)
  linarith only [h₁,h₂,ht]

end OrdinaryLieb.Tilt
