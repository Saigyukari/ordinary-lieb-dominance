module
public import OrdinaryLieb.MatchFormula
public import OrdinaryLieb.Reduction

/-! A trace comparison with an optional sign twist. Positivity is required
only on Gram data. The conclusion is centered at the permanent. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young Matrix
open scoped Classical ComplexOrder
variable {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}

def sgn (ε : Bool) (g : SG n) : ℝ := if ε then (Perm.sign g:ℤ) else 1
def shape (ε : Bool) (μ : n.Partition) := if ε then μ.conjugate else μ
def testVal (ε : Bool) (H : Matrix (Fin n) (Fin n) ℂ) :=
  integrate fun g : SG n => (sgn ε g : ℂ) * word H g
def excess (H : Matrix (Fin n) (Fin n) ℂ) (μ : n.Partition) :=
  (value (X μ) H).re - H.permanent.re

theorem excess_iff (ha : H.PosSemidef) (μ : n.Partition) :
    excess H μ ≤ 0 ↔ value (X μ) H ≤ H.permanent := by
  have hv := (Complex.nonneg_iff.mp (simple_value_nonneg (simple μ) ha)).2
  have hw := (Complex.nonneg_iff.mp (permanent_nonneg ha)).2
  rw [excess,sub_nonpos,Complex.le_def,hv.symm,hw.symm,eq_self,and_true]

@[simp] theorem sgn_one (ε : Bool) : sgn (n := n) ε 1 = 1 := by simp [sgn]

theorem sgn_mul (ε : Bool) (g k : SG n) : sgn ε (g*k)=sgn ε g*sgn ε k := by
  cases ε <;> simp [sgn]

@[simp] theorem sgn_inv (ε : Bool) (g : SG n) : sgn ε g⁻¹=sgn ε g := by
  cases ε <;> simp [sgn]

@[simp] theorem sgn_conj (ε : Bool) (g k : SG n) : sgn ε (g*k*g⁻¹)=sgn ε k := by
  rw [sgn_mul,sgn_mul,mul_comm (sgn ε g),mul_assoc,← sgn_mul,mul_inv_cancel,sgn_one,mul_one]

theorem shape_ratio (ε : Bool) (μ : n.Partition) (g : SG n) :
    characterRatio (X (shape ε μ)) g = (tr μ (U g):ℂ) * sgn ε g := by
  rw [tr_U_score,← Growth.ratio_rep,← X_char]
  cases ε
  · simp [shape,sgn]
  simp [shape,sgn,transposed_ratio,mul_comm]

theorem test_P (ε : Bool) (H : Matrix (Fin n) (Fin n) ℂ) (μ : n.Partition) :
    testVal ε H (P μ) = (pl μ:ℂ) * value (X (shape ε μ)) H := by
  rw [P,map_sum,value,mul_sum]
  apply sum_congr rfl
  intro g _
  rw [map_smul,testVal,integrate_U,shape_ratio,tr_U,Complex.real_smul,Complex.ofReal_mul]
  ring

theorem test_conj (ε : Bool) (H : Matrix (Fin n) (Fin n) ℂ) (g : SG n) (x : A n) :
    testVal ε H (U g*x*U g⁻¹) = testVal ε (H.submatrix g g) x := by
  induction x using MonoidAlgebra.induction_on with
  | of k =>
    change testVal _ _ (U g*U k*U g⁻¹) = testVal _ _ (U k)
    rw [← map_mul,← map_mul,testVal,testVal,integrate_U,integrate_U,sgn_conj]
    congr 1
    symm
    exact Fintype.prod_equiv g _ _ (fun i => by simp)
  | add _ _ hx hy => rw [mul_add,add_mul,map_add,hx,hy,map_add]
  | smul _ _ hx => rw [mul_smul_comm,smul_mul_assoc,map_smul,hx,map_smul]

def OnProducts (ε : Bool) (x : A n) :=
  ∀ H : Matrix (Fin n) (Fin n) ℂ, H.PosSemidef → 0 ≤ (testVal ε H x).re

theorem central_test {ε : Bool} {x : A n} (ha : H.PosSemidef)
    (hp : OnProducts ε x) (hz : reg x = 0) :
    0 ≤ ∑ ν : n.Partition, pl ν * tr ν x * excess H (shape ε ν) := by
  let a : ℝ := Fintype.card (SG n)
  have h : 0 ≤ (testVal ε H (centralSum x)).re := by
    rw [centralSum,map_sum,Complex.re_sum]
    exact sum_nonneg fun g _ => by rw [test_conj];exact hp _ (ha.submatrix _)
  have he : centralSum x = ∑ ν : n.Partition, (a * tr ν x) • P ν := by
    conv_lhs => rw [← one_mul (centralSum x),← sum_P n,sum_mul]
    exact sum_congr rfl fun ν _ => by rw [P_central ν (centralSum_comm _),tr_centralSum]
  have hn : 0 < a := by unfold a; positivity
  apply nonneg_of_mul_nonneg_right _ hn
  convert h using 1
  rw [he,map_sum,Complex.re_sum]
  simp only [excess,mul_sub,sum_sub_distrib,← sum_mul,← reg_decomp,hz,zero_mul,sub_zero]
  rw [mul_sum]
  exact sum_congr rfl fun μ _ => by
    rw [map_smul,test_P,Complex.real_smul,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    ring

end OrdinaryLieb.Exchange
