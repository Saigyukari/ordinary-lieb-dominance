module
public import OrdinaryLieb.SlotDimension

/-! The partial trace of a rectangle at a prescribed old type is a
strictly positive multiple of the projection onto that type. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} [Fintype D] [DecidableEq D] {m k n : ℕ}

open YoungDiagram
variable {μ : m.Partition} {Λ : (m+k).Partition} {p b : ℕ}
def face (μ : m.Partition) (Λ : (m+k).Partition) := P Λ * incl (cut m k) (P μ)

theorem face_proj (μ : m.Partition) (Λ : (m+k).Partition) : Proj (face μ Λ) :=
  branch_proj _ _ _

theorem reg_ext {x y : A n} (e : ∀ z, reg (x*z)=reg (y*z)) : x=y := by
  apply Exchange.ext
  intro g
  rw [← reg_right x g,← reg_right y g,e]

theorem close_face (D : Type) [Fintype D] [DecidableEq D] (e : ofPartition Λ = rect (Fintype.card D) p)
    (hh : height μ ≤ Fintype.card D) (hw : width μ ≤ p) :
    ∃ a : ℝ, 0<a ∧ ∀ i j : Words m D,
      ∑ v : Words k D, act D (face μ Λ) (Fin.append i v) (Fin.append j v) =
        (a:ℂ) * act D (P μ) i j := by
  obtain ⟨y,hy,gy⟩ := close_block D false m k (face μ Λ)
  simp only [signAct_false] at hy
  let r := ∏ i ∈ skew μ Λ, ((Fintype.card D:ℝ)-dir false*(cellContent i:ℝ))
  have hr : 0 < r := by
    have hb : height Λ ≤ Fintype.card D := by
      rw [height,Exchange.col,e,colLen_rect]
      split <;> omega
    exact prod_pos fun _ hi => wt_high hb (mem_sdiff.mp hi).1
  have he : wt (cut m k) false (Fintype.card D) * face μ Λ = r • face μ Λ := by
    rw [face,← mul_assoc,← (P_comm _ _).eq]
    exact wt_scalar _ _ _ (by rw [e];exact inside_rect hh hw)
  have hg (z) : reg (y*z) = r * reg (face μ Λ * incl (cut m k) z) := by
    rw [← gy,he,smul_mul_assoc,map_smul,smul_eq_mul]
  have hfix (z) : Commute (face μ Λ) (incl (cut m k) z) :=
    (P_comm _ _).mul_left ((P_comm _ _).map _)
  have hc (z) : Commute y z := by
    apply reg_ext
    intro u
    rw [reg_comm (z*y),← mul_assoc u,reg_comm _ y,mul_assoc y,hg,hg,map_mul (incl _),map_mul (incl _),
      ← mul_assoc (face _ _),← mul_assoc (face _ _),(hfix z).eq,mul_assoc,reg_comm (incl _ _)]
  have hp : y * P μ = y := by
    apply reg_ext
    intro z
    rw [mul_assoc,hg,hg,map_mul (incl _),← mul_assoc (face _ _),face,mul_assoc (P Λ),← map_mul,P_sq]
  have hn : 0 < tr μ y := by
    have h := hg 1
    rw [map_one,mul_one,mul_one,← hp,(hc _).eq,reg_P_mul] at h
    exact pos_of_mul_pos_right (h.symm ▸ mul_pos hr (rectangle_trace e hh hw)) (pl_pos μ).le
  refine ⟨tr μ y,hn,fun i j => ?_⟩
  have hp' : y = tr μ y • P μ := hp.symm.trans ((hc _).eq.trans (P_central μ hc))
  rw [hy,show act D y = act D (tr μ y • P μ) from congrArg (act D) hp',map_smul,Matrix.smul_apply,Complex.real_smul]

end OrdinaryLieb.Slots
