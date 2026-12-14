module
public import OrdinaryLieb.HeightBands

/-! The tensor test holds outside the analytic window. These ranges cover all possible least-height violations. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d : ℕ} {x t : ℝ} {μ : m.Partition} {S : Finset ℕ}


variable {h : ℕ}

theorem through_middle (hh : 13 ≤ h) (hu : h ≤ 24) (hw : h ≤ b)
    (hr : ¬ Envelope.Region h b) : Uniform b ((h:ℝ)-2) := by
  have h₁ : h ≤ 17 → 4*h ≤ b+35 := by
    intro he
    by_contra ht
    exact hr (by constructor <;> omega)
  have h₂ : 18 ≤ h → h ≤ 21 → 2*h+1 ≤ b := by
    intro he he'
    by_contra ht
    exact hr (by constructor <;> omega)
  have h₃ : 22 ≤ h → 4*h ≤ b+41 := by
    intro he
    by_contra ht
    exact hr (by constructor <;> omega)
  interval_cases h <;> norm_num
  · exact band13 (by omega)
  · exact band14 (by omega)
  · exact band15 (by omega)
  · exact band16 (by omega)
  · exact band17 (by omega)
  · exact band18 (by omega)
  · exact band19 (by omega)
  · exact band20 (by omega)
  · exact band21 (by omega)
  · exact band22 (by omega)
  · exact band23 (by omega)
  exact band24 (by omega)

theorem outside : Outside := by
  intro h b hh hw hr m μ
  by_cases hl : h ≤ 12
  · exact low_height hh hl hw μ
  by_cases hu : h ≤ 24
  · exact (through_middle (by omega) hu hw hr).types hh (by linarith)
      (by linarith [show (h:ℝ) ≤ b by exact_mod_cast hw]) μ
  have he : 100*h ≤ 37*b := by
    by_contra ht
    exact hr (by constructor <;> omega)
  exact wide_types (by omega) he μ

end OrdinaryLieb.Spectral
