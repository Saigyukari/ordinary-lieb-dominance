module
public import OrdinaryLieb.ColorExclusion

/-! A projection resolution of the exchange moments. All the moments
use the very same family of old states. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} [Fintype D] [DecidableEq D] {m k n : ℕ}

variable {b j : ℕ} {y : Ket n D} (V : Fin b → D → ℂ)

theorem moment_perm (u v : D → ℂ) (g : SG n) (y : Ket n D) (j : ℕ) :
    momentOp u v univ j *ᵥ run (U g) y =
      run (U g) (momentOp u v univ j *ᵥ y) := by
  have he := perm_subsets univ g j (fun t => mask u v t *ᵥ run (U g) y)
  rw [image_univ_of_surjective g.surjective] at he
  simp only [momentOp,sum_mulVec,he,mask_perm,run_total]

theorem moment_comm (u v : D → ℂ) (x : A n) (y : Ket n D) (j : ℕ) :
    momentOp u v univ j *ᵥ run x y = run x (momentOp u v univ j *ᵥ y) := by
  induction x using MonoidAlgebra.induction_on with
  | of g => exact moment_perm u v g y j
  | add _ _ ha hb => rw [run_add,mulVec_add,ha,hb,run_add]
  | smul _ _ ha => rw [run_smul,mulVec_smul,ha,run_smul]

theorem B_resolution {I : Type} [Fintype I] (p : I → A n) (w : I → ℝ) (a : ℝ)
    (hp : ∀ i, Proj (p i)) (he : run (∑ i, w i • p i) y = a • y) (j : ℕ) :
    ∑ i, w i * B (run (p i) y) V j = a * B y V j := by
  have h (u v : D → ℂ) :
      ∑ i, (w i:ℂ) * (ip u v^(b-j) *
        ip (run (p i) y) (momentOp u v univ j *ᵥ run (p i) y)) =
      (a:ℂ) * (ip u v^(b-j) * ip y (momentOp u v univ j *ᵥ y)) := by
    have hh i : ip (run (p i) y) (momentOp u v univ j *ᵥ run (p i) y) =
        ip y (momentOp u v univ j *ᵥ run (p i) y) := by
      rw [moment_comm,run_move,(hp i).self,← run_mul,(hp i).square]
    simp only [hh,mul_left_comm (w _ : ℂ) (ip u v ^ _),← mul_sum,
      ← ip_smulR,← ip_sum,← mulVec_smul,← mulVec_sum,← run_smul,← run_sum,he]
    rw [mulVec_smul,ip_smulR,mul_left_comm]
  have hh := probe_congr V h
  rw [probe_sum,probe_mul] at hh
  simp only [probe_mul] at hh
  simpa only [B_eq,Complex.re_sum,Complex.re_ofReal_mul] using congrArg Complex.re hh

theorem B_shapes (y : Ket n D) (j : ℕ) :
    ∑ ν : n.Partition, B (run (P ν) y) V j = B y V j := by
  simpa only [one_mul] using B_resolution V (y:=y) P (fun _ => 1) 1 P_proj
    (by simp only [one_smul,sum_P,run_one]) j

theorem B_colors {ν : n.Partition} (hy : run (P ν) y=y) (j : ℕ) :
    ∑ c : Coloring n b, count c * B (run (alt c) y) V j = cellsWt true b ν * B y V j := by
  apply B_resolution V alt count _ alt_proj
  conv_lhs => arg 2;rw [← hy]
  rw [← run_mul,alt_sum,← (P_comm _ _).eq,wt_total,run_smul,hy]

end OrdinaryLieb.Slots
