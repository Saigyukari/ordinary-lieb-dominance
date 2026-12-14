module
public import OrdinaryLieb.SlotNewton

/-! Bilinear extension from pure powers to a symmetric product. These
are the actual Gram-vector probes used for the first row. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} {m k n : ℕ}

variable {b : ℕ} (V : Fin b → D → ℂ)
def pw (s : Finset (Fin b)) := (b.factorial:ℂ)⁻¹ * (-1:ℂ)^s.card
abbrev families (b : ℕ) := (univ : Finset (Fin b)).powerset
def probe (V : Fin b → D → ℂ) (F : (D → ℂ) → (D → ℂ) → ℂ) :=
  ∑ s ∈ families b, ∑ t ∈ families b, conj (pw s)*pw t * F (off V s) (off V t)

theorem built_sum : built V = ∑ s ∈ families b, pw s • power (off V s) b := by
  funext i
  simp only [built,sym,Finset.sum_apply,pw,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,
    ← polarization]

theorem probe_congr {F G : (D → ℂ) → (D → ℂ) → ℂ} (he : ∀ u v, F u v = G u v) :
    probe V F = probe V G := by rw [funext (fun u => funext (he u))]

theorem probe_mul (a : ℂ) (F : (D → ℂ) → (D → ℂ) → ℂ) :
    probe V (fun u v => a * F u v) = a * probe V F := by
  simp only [probe,mul_sum,mul_left_comm _ a]

theorem probe_sum {ι : Type*} (s : Finset ι) (F : ι → (D → ℂ) → (D → ℂ) → ℂ) :
    probe V (fun u v => ∑ i ∈ s, F i u v) = ∑ i ∈ s, probe V (F i) := by
  simp only [probe,mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem tens_total {ι : Type*} (s : Finset ι) (y : Ket m D) (g : ι → Ket k D) :
    tens y (∑ i ∈ s, g i) = ∑ i ∈ s, tens y (g i) := by
  funext w;simp only [tens,Finset.sum_apply,mul_sum]

variable [Fintype D] [DecidableEq D]
theorem built_ip (y : Ket m D) (x : A (m+b)) :
    ip (tens y (built V)) (run x (tens y (built V))) =
    probe V (fun u v => ip (tens y (power u b)) (run x (tens y (power v b)))) := by
  rw [built_sum,tens_total,ip_sum_left,run_total]
  refine sum_congr rfl fun s _ => ?_
  rw [ip_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [tens_smul,tens_smul,run_scale,ip_smul_left,ip_smul,mul_assoc]

def hit (y : Ket m D) (V : Fin b → D → ℂ) (s : Finset (Fin m)) : ℝ :=
  (probe V fun u v => ip u v^(b-s.card) * ip y (mask u v s *ᵥ y)).re
def BOn (y : Ket m D) (V : Fin b → D → ℂ) (w : Finset (Fin m)) (j : ℕ) : ℝ :=
  ∑ s ∈ powersetCard j w, hit y V s
def B (y : Ket m D) (V : Fin b → D → ℂ) := BOn y V univ

theorem B_eq (y : Ket m D) (j : ℕ) :
    B y V j = (probe V (fun u v => ip u v^(b-j) * ip y
      (momentOp u v (univ : Finset (Fin m)) j *ᵥ y))).re := by
  simp only [momentOp,sum_mulVec,ip_sum,mul_sum,probe_sum,Complex.re_sum,B,BOn,hit]
  exact sum_congr rfl fun s hs => by rw [(mem_powersetCard.mp hs).2]

theorem B_large (y : Ket m D) {j : ℕ} (h : m < j) : B y V j = 0 := by
  have he : powersetCard j (univ : Finset (Fin m)) = ∅ :=
    eq_empty_of_forall_notMem fun s hs => by
      obtain ⟨ha,hb⟩ := mem_powersetCard.mp hs
      have := card_le_card ha
      rw [card_univ,Fintype.card_fin] at this
      omega
  rw [B,BOn,he,sum_empty]


def expected (y : Ket m D) (f : Ket b D) (t : ℝ) : ℝ :=
  (ip (tens y f) (run (jm (cut m b) t) (tens y f))).re

def raw (b : ℕ) (a : ℕ → ℝ) (z : ℝ) :=
  ∑ j ∈ range (b+1), ((b.descFactorial j:ℝ)*falling z (b-j))*a j

theorem unpolarized (u v : D → ℂ) (y : Ket m D) (z : ℝ) :
    (-1:ℂ)^b * ip (tens y (power u b))
      (run (jm (cut m b) ((b:ℝ)-1-z)) (tens y (power v b))) =
    ∑ j ∈ range (b+1), ((b.descFactorial j:ℂ)*(falling z (b-j):ℂ)) *
      (ip u v^(b-j) * ip y (momentOp u v (univ : Finset (Fin m)) j *ᵥ y)) := by
  rw [kernel_ip,← ip_smul,← smul_mulVec,kernel_newton,sum_mulVec,ip_sum]
  simp only [smul_mulVec,ip_smul,coef,mul_assoc]

theorem raw_B (y : Ket m D) (z : ℝ) :
    raw b (B y V) z = (-1:ℝ)^b * expected y (built V) ((b:ℝ)-1-z) := by
  have e := probe_congr V (fun u v => unpolarized (b:=b) u v y z)
  rw [probe_mul,← built_ip,probe_sum] at e
  have h := congrArg Complex.re e
  rw [Complex.re_sum] at h
  have e1 : Complex.ofReal ((-1:ℝ)^b) = (-1:ℂ)^b := by simp
  rw [← e1,Complex.re_ofReal_mul] at h
  rw [expected,h,raw]
  refine sum_congr rfl fun j _ => ?_
  rw [B_eq,probe_mul,← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.re_ofReal_mul]

end OrdinaryLieb.Slots
