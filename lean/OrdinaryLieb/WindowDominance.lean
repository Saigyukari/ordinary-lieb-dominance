module
public import OrdinaryLieb.LargeEnergy

/-! The analytic comparison on the entire allowed Young-diagram window.
Every inequality here is uniform in both the order and the Gram data. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb
open Matrix Finset Equiv Cap Gauss Young
open scoped ComplexOrder

theorem scaling_exists {κ : Type} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℂ) (hb : Correlation B) :
    ∃ d : κ → ℂ, (∀ i, d i ≠ 0) ∧ Energy.Scaled (rescale d B) := by
  obtain ⟨M,hM⟩ := factor_psd hb.psd
  let a := fun i => M i
  have ha (i : κ) : energy (a i) = 1 := by
    have hh := hb.unit i
    rw [hM,gram_diag] at hh
    exact Complex.ofReal_injective (by rw [Complex.ofReal_one];exact hh)
  obtain ⟨W,hW,hb'⟩ := dual_max ha
  have hw : Optimum a W := ⟨hW,hb'⟩
  refine ⟨roots (Optimum.weights a W),roots_nn (Optimum.positive a W),?_⟩
  have hh := hw.scaled_plan ha
  rw [Optimum.rows,gram_scale] at hh
  rw [hM]
  exact hh

theorem window_dominance {n h w : ℕ} {Λ : n.Partition}
    (v : Window Λ h w) (r : Envelope.Region h w) : Dominates (S Λ) := by
  have hn : 0 < n := (pow_pos v.pos 2).trans_le v.size.1
  exact Energy.dominance_of_scaling (S Λ) (by simpa) scaling_exists
    (Energy.diagram_coefficients v r)

theorem window_bound {n h w : ℕ} {Λ : n.Partition}
    (v : Window Λ h w) (r : Envelope.Region h w)
    (A : Matrix (Fin n) (Fin n) ℂ) (ha : A.PosSemidef) : value (X Λ) A ≤ A.permanent := by
  rw [X_char,value_rep]
  exact window_dominance v r A ha

end OrdinaryLieb
