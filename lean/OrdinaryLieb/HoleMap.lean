module
public import OrdinaryLieb.RectFrame

/-! Compressing a rectangle along its old tensor slots gives a family of
antilinear maps to the complementary shape. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} [Fintype D] [DecidableEq D] {m k n : ℕ}

open YoungDiagram
variable {μ : m.Partition} {α : k.Partition} {Λ : (m+k).Partition} {p b : ℕ}

def curve (ψ : Ket (m+k) D) : Matrix (Words k D) (Words m D) ℂ :=
  Matrix.of fun v i => ψ (Fin.append i v)
def frame (μ : m.Partition) (Λ : (m+k).Partition) (i : Words (m+k) D) : Ket (m+k) D :=
  (act D (face μ Λ)).col i
def hole (μ : m.Partition) (Λ : (m+k).Partition) (i : Words (m+k) D) (y : Ket m D) :=
  curve (frame μ Λ i) *ᵥ star y

theorem frame_run (x : A (m+k)) (hx : x * face μ Λ = face μ Λ) (i : Words (m+k) D) :
    run x (frame μ Λ i) = frame μ Λ i := by
  change (act D x * act D (face μ Λ)).col i = _
  rw [← map_mul,hx];rfl

theorem frame_type (μ : m.Partition) (Λ : (m+k).Partition) (i : Words (m+k) D) :
    run (P Λ) (frame μ Λ i) = frame μ Λ i :=
  frame_run _ (by rw [face,← mul_assoc,P_sq]) _

theorem curve_run (x : A k) (ψ : Ket (m+k) D) :
    act D x * curve ψ = curve (run (induce (after m k) x) ψ) := by
  ext i j
  exact (run_after x ψ j i).symm

theorem hole_type (e : ofPartition Λ = rect b p) (a : Mirror b p μ α)
    (i : Words (m+k) D) (y : Ket m D) : run (P α) (hole μ Λ i y) = hole μ Λ i y := by
  have hx : induce (after m k) (P α) * face μ Λ = face μ Λ := by
    have he : face μ Λ * induce (after m k) (P α) = face μ Λ := mirror_projection e a
    simpa only [dag_mul,(face_proj _ _).self,dag_induce,dag_P] using congrArg dag he
  rw [hole,run,mulVec_mulVec,curve_run,frame_run _ hx]

theorem frame_sum (D : Type) [Fintype D] [DecidableEq D] (e : ofPartition Λ = rect (Fintype.card D) p)
    (hh : height μ ≤ Fintype.card D) (hw : width μ ≤ p) :
    ∃ a : ℝ, 0<a ∧ ∑ i : Words (m+k) D, (curve (frame μ Λ i))ᴴ * curve (frame μ Λ i) =
      (a:ℂ) • (act D (P μ))ᵀ := by
  obtain ⟨a,ha,ht⟩ := close_face D e hh hw
  refine ⟨a,ha,?_⟩
  ext r s
  rw [Matrix.sum_apply,Matrix.smul_apply,transpose_apply,smul_eq_mul,← ht]
  simp only [Matrix.mul_apply,conjTranspose_apply,curve,Matrix.of_apply,frame,col_apply]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  have he := (face_proj μ Λ)
  have h : act D (face μ Λ) * (act D (face μ Λ))ᴴ = act D (face μ Λ) := by
    rw [← act_dag,he.self,← map_mul,he.square]
  conv_rhs => rw [← h,Matrix.mul_apply]
  exact sum_congr rfl fun i _ => (mul_comm _ _)

omit [DecidableEq D] in
theorem ip_transpose (M : Mat n D) (y z : Ket n D) :
    ip (star y) (Mᵀ *ᵥ star z) = ip z (M *ᵥ y) := by
  rw [ip,star_star,mulVec_transpose,dotProduct_comm,← dotProduct_mulVec,ip]


def Resolves (D : Type) [Fintype D] [DecidableEq D] (μ : m.Partition) (Λ : (m+k).Partition)
    (a : ℝ) := ∑ i : Words (m+k) D, (curve (frame μ Λ i))ᴴ * curve (frame μ Λ i) =
      (a:ℂ) • (act D (P μ))ᵀ

theorem transfer {a : ℝ} (ha : Resolves D μ Λ a) (B : Mat m D) (K : Mat k D)
    (he : ∀ i, K * curve (frame μ Λ i) = curve (frame μ Λ i) * Bᵀ)
    {y : Ket m D} (hy : run (P μ) y = y) (z : Ket m D) :
    ∑ i, ip (hole μ Λ i y) (K *ᵥ hole μ Λ i z) = (a:ℂ) * ip z (B *ᵥ y) := by
  simp only [hole,mulVec_mulVec,he,ip_move,← Matrix.mul_assoc]
  rw [← ip_sum,← sum_mulVec,← sum_mul,show _ = (a:ℂ) • (act D (P μ))ᵀ from ha,
    smul_mul_assoc,← transpose_mul,smul_mulVec,ip_smul,ip_transpose,← mulVec_mulVec]
  rw [show act D (P μ) *ᵥ y = y from hy]

theorem hole_energy {a : ℝ} (ha : Resolves D μ Λ a)
    {y : Ket m D} (hy : run (P μ) y = y) :
    ∑ i, energy (hole μ Λ i y) = a * energy y := by
  have h := transfer ha 1 1 (fun i => by rw [transpose_one,Matrix.one_mul,Matrix.mul_one]) hy y
  apply Complex.ofReal_injective
  simpa only [one_mulVec,ip_self,Complex.ofReal_sum,Complex.ofReal_mul] using h

end OrdinaryLieb.Slots
