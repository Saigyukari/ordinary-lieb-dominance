module
public import OrdinaryLieb.Bosons

/-! The particle–hole identity for arbitrary symmetric probes, with no
positivity or product assumption on the probe needed here. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} [Fintype D] [DecidableEq D] {m k n : ℕ}

open YoungDiagram
variable {p r : ℕ} {Λ : (m+k).Partition}
section Pair
variable {I : Type} [Fintype I]
theorem ip_zero_left (x : I → ℂ) : ip 0 x = 0 := by simp [ip]
theorem ip_add_left (x y z : I → ℂ) : ip (x+y) z = ip x z + ip y z := by
  rw [← ip_conj,ip_add,map_add,ip_conj,ip_conj]
theorem ip_smul_left (x y : I → ℂ) (a : ℂ) : ip (a • x) y = conj a * ip x y := by
  rw [← ip_conj,ip_smul,map_mul,ip_conj]
theorem ip_sum_left {ι : Type*} (s : Finset ι) (f : ι → I → ℂ) (u : I → ℂ) :
    ip (∑ i ∈ s, f i) u = ∑ i ∈ s, ip (f i) u := by
  simp only [← ip_conj u,ip_sum,map_sum]
end Pair
omit [Fintype D] [DecidableEq D] in
theorem tens_zero (y : Ket m D) : tens y (0:Ket k D) = 0 := by funext i;simp [tens]
omit [Fintype D] [DecidableEq D] in
theorem tens_add (y : Ket m D) (f g : Ket k D) :
    tens y (f+g) = tens y f + tens y g := by funext i;simp [tens,mul_add]
omit [Fintype D] [DecidableEq D] in
theorem tens_smul (y : Ket m D) (f : Ket k D) (a : ℂ) :
    tens y (a • f) = a • tens y f := by funext i;simp [tens,mul_left_comm]
theorem run_nil (x : A n) : run x (0:Ket n D) = 0 := by rw [run,mulVec_zero]
theorem run_plus (x : A n) (y z : Ket n D) : run x (y+z) = run x y + run x z := mulVec_add _ _ _
theorem run_scale (x : A n) (y : Ket n D) (a : ℂ) : run x (a • y) = a • run x y := mulVec_smul _ _ _
theorem run_total {ι : Type*} (x : A n) (s : Finset ι) (y : ι → Ket n D) :
    run x (∑ i ∈ s, y i) = ∑ i ∈ s, run x (y i) := mulVec_sum _ _ _

theorem boson_transfer {a : ℝ} {μ : m.Partition} (ha : Resolves D μ Λ a)
    (he : ofPartition Λ = rect (Fintype.card D) p)
    {y : Ket m D} (hy : run (P μ) y = y) (t : ℝ) {f g : Ket r D}
    (hf : Boson f) (hg : Boson g) :
    ∑ i, ip (tens (hole μ Λ i y) f)
        (run (jm (cut k r) (p+(r:ℝ)-1-t)) (tens (hole μ Λ i y) g)) =
      (a:ℂ) * (-1:ℂ)^r * ip (tens y f) (run (jm (cut m r) t) (tens y g)) := by
  apply hf.induct
  · intro u
    apply hg.induct
    · intro v
      exact pure_transfer u v ha he hy t r
    · simp only [tens_zero,run_nil,ip_zero,sum_const_zero,mul_zero]
    · intro x z hx hz
      rw [tens_add,run_plus,ip_add,mul_add,← hx,← hz]
      simp only [tens_add,run_plus,ip_add,sum_add_distrib]
    intro c x hx
    rw [tens_smul,run_scale,ip_smul,mul_left_comm,← hx]
    simp only [tens_smul,run_scale,ip_smul,mul_sum]
  · simp only [tens_zero,ip_zero_left,sum_const_zero,mul_zero]
  · intro x z hx hz
    rw [tens_add,ip_add_left,mul_add,← hx,← hz]
    simp only [tens_add,ip_add_left,sum_add_distrib]
  intro c x hx
  rw [tens_smul,ip_smul_left,mul_left_comm,← hx]
  simp only [tens_smul,ip_smul_left,mul_sum]

end OrdinaryLieb.Slots
