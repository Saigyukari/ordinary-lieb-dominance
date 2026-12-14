module
public import OrdinaryLieb.SlotKernel

/-! Exact reversal of the compressed exchange polynomial under rectangular
complement. This is the source of the mixed spectrum. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} [Fintype D] [DecidableEq D] {m k n : ℕ}

open YoungDiagram
variable (u v : D → ℂ)
theorem kernel_first (m : ℕ) (t : ℝ) (r : ℕ) :
    kernel u v m t (r+1) = step u v m t * kernel u v m (t-1) r := by
  induction r with
  | zero => simp [kernel]
  | succ r ih =>
    rw [kernel,ih,mul_assoc,kernel,
      show t-↑(r+1)=t-1-r by push_cast;ring]

variable {p : ℕ} {Λ : (m+k).Partition} {ψ : Ket (m+k) D}
theorem step_transfer (he : ofPartition Λ = rect (Fintype.card D) p)
    (hψ : run (P Λ) ψ = ψ) (x : ℝ) :
    step u v k (p-x) * curve ψ = -(curve ψ * (step u v m x)ᵀ) := by
  rw [step,step,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,number_holes u v he hψ,
    transpose_sub,transpose_smul,transpose_one,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
    Complex.ofReal_sub,Complex.ofReal_natCast,sub_mul,sub_smul]
  abel

theorem kernel_transfer (he : ofPartition Λ = rect (Fintype.card D) p)
    (hψ : run (P Λ) ψ = ψ) (t : ℝ) (r : ℕ) :
    kernel u v k (p+(r:ℝ)-1-t) r * curve ψ =
      curve ψ * (((-1:ℂ)^r) • kernel u v m t r)ᵀ := by
  induction r generalizing t with
  | zero => rw [kernel,kernel,pow_zero,one_smul,transpose_one,Matrix.one_mul,Matrix.mul_one]
  | succ r ih =>
    rw [kernel,Matrix.mul_assoc,
      show (p:ℝ)+↑(r+1)-1-t-↑r=p-t by push_cast;ring,step_transfer u v he hψ,Matrix.mul_neg,
      ← Matrix.mul_assoc,show (p:ℝ)+↑(r+1)-1-t=p+↑r-1-(t-1) by push_cast;ring,ih,
      kernel_first,← smul_mul_assoc,transpose_smul,transpose_mul,transpose_smul,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,Matrix.mul_smul,pow_succ,mul_neg_one,
      neg_smul,Matrix.mul_neg,Matrix.mul_smul]

theorem pure_transfer {a : ℝ} {μ : m.Partition} (ha : Resolves D μ Λ a)
    (he : ofPartition Λ = rect (Fintype.card D) p)
    {y : Ket m D} (hy : run (P μ) y = y) (t : ℝ) (r : ℕ) :
    ∑ i, ip (tens (hole μ Λ i y) (power u r))
        (run (jm (cut k r) (p+(r:ℝ)-1-t)) (tens (hole μ Λ i y) (power v r))) =
      (a:ℂ) * (-1:ℂ)^r * ip (tens y (power u r)) (run (jm (cut m r) t) (tens y (power v r))) := by
  simp only [kernel_ip]
  have hh := transfer ha _ _ (fun i => kernel_transfer u v he (frame_type μ Λ i) t r) hy y
  rw [hh,smul_mulVec,ip_smul,mul_assoc]

end OrdinaryLieb.Slots
