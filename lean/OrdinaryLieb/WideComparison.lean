module
public import OrdinaryLieb.EntropyGap

/-! Every order in the wide range. Replacing the reference height by a larger real number is monotone. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d : ℕ} {x t : ℝ} {μ : m.Partition} {S : Finset ℕ}


def Uniform (b : ℕ) (x : ℝ) : Prop :=
  ∀ (m : ℕ) (μ : m.Partition), Bounds b x μ → Certificate b x μ

theorem bounds_of_height {h : ℕ} (hb : 2 ≤ h) (hw : h ≤ b) (hk : (h:ℝ) ≤ x+2)
    (hx : x+2 ≤ b) (hh : height μ ≤ h-1) (hu : width μ ≤ b) :
    Bounds b x μ := by
  have hp : (2:ℝ) ≤ h := by exact_mod_cast hb
  refine ⟨hb.trans hw,by linarith,hx,hu,fun i => ?_⟩
  have he := (col_anti μ (Nat.zero_le i)).trans hh
  have ha : short μ i+2 ≤ h := by unfold short;omega
  linarith only [hk,show (short μ i:ℝ)+2 ≤ h by exact_mod_cast ha]

theorem Uniform.types {h : ℕ} (u : Uniform b x) (hb : 2 ≤ h)
    (hk : (h:ℝ) ≤ x+2) (hx : x+2 ≤ b) : AllTypes b (h-1) := by
  intro m μ hh hw
  have a := bounds_of_height hb (by exact_mod_cast hk.trans hx) hk hx hh hw
  apply (u m μ a).lower
  · rw [Nat.cast_sub (by omega),Nat.cast_one]
    linarith [show (2:ℝ) ≤ h by exact_mod_cast hb]
  rw [Nat.cast_sub (by omega),Nat.cast_one];linarith

theorem wide_uniform (hb : 68 ≤ b) : Uniform b (wideRef b) :=
  fun _ _ a => wide_of_gap entropy_gap hb a

theorem wide_types {h : ℕ} (hh : 25 ≤ h) (hw : 100*h ≤ 37*b) :
    AllTypes b (h-1) := by
  refine Uniform.types (wide_uniform (b:=b) (by omega)) (by omega) ?_ ?_
  · unfold wideRef
    linarith [show (100:ℝ)*h ≤ 37*b by exact_mod_cast hw]
  unfold wideRef
  linarith [Nat.cast_nonneg (α:=ℝ) b]

end OrdinaryLieb.Spectral
