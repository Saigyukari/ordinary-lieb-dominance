module
public import OrdinaryLieb.Projections
public import OrdinaryLieb.Isometry

/-! Central idempotents in the real symmetric group algebra. The scalar
action of an element of the center is proved by character averaging. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young Growth
open scoped Classical
variable {m n : ℕ}
abbrev SG (n : ℕ) := Perm (Fin n)
abbrev A (n : ℕ) := GA (SG n)

def tr (μ : n.Partition) : A n →ₗ[ℝ] ℝ := integrate fun g => psi μ g.cycleType
def P (μ : n.Partition) : A n := ∑ g : SG n, (pl μ * psi μ g.cycleType) • U g

@[simp] theorem tr_U (μ : n.Partition) (g : SG n) : tr μ (U g) = psi μ g.cycleType :=
  integrate_U _ g

theorem psi_one (μ : n.Partition) : psi μ 0 = 1 := by simp [psi]
theorem psi_inv (μ : n.Partition) (g : SG n) : psi μ g⁻¹.cycleType = psi μ g.cycleType := by
  simp

@[simp] theorem tr_one (μ : n.Partition) : tr μ 1 = 1 := by
  rw [← map_one (U (G := SG n)), tr_U, Perm.cycleType_one, psi_one]

theorem tr_U_score (μ : n.Partition) (g : SG n) : (tr μ (U g) : ℂ) = score (S μ) g := by
  rw [tr_U,psi_g,X_char,ratio_rep]

theorem tr_comm (μ : n.Partition) (x y : A n) : tr μ (x*y) = tr μ (y*x) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    induction y using MonoidAlgebra.induction_on with
    | of h =>
      change tr μ (U g * U h) = tr μ (U h * U g)
      rw [← map_mul,← map_mul,tr_U,tr_U]
      have h' := Perm.cycleType_conj (σ := h*g) (τ := g)
      rw [← mul_assoc, mul_assoc (g*h),mul_inv_cancel,mul_one] at h'
      rw [h']
    | add x y hx hy => rw [mul_add,add_mul,map_add,map_add,hx,hy]
    | smul r x hx => rw [mul_smul_comm,smul_mul_assoc,map_smul,map_smul,hx]
  | add x y hx hy => rw [add_mul,mul_add,map_add,map_add,hx,hy]
  | smul r x hx => rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,hx]

theorem tr_dag (μ : n.Partition) (x : A n) : tr μ (dag x) = tr μ x := by
  induction x using MonoidAlgebra.induction_on with
  | of g => change tr μ (dag (U g)) = tr μ (U g); rw [dag_U,tr_U,tr_U,psi_inv]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | smul r x hx => rw [map_smul,map_smul,hx,map_smul]

theorem atG_P (μ : n.Partition) (g : SG n) :
    atG g (P μ) = pl μ * psi μ g.cycleType := by
  simp only [P,map_sum,map_smul,atG_U,smul_eq_mul,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,ite_true]

@[simp] theorem reg_P (μ : n.Partition) : reg (P μ) = pl μ := by
  rw [reg,atG_P,Perm.cycleType_one,psi_one,mul_one]

theorem reg_P_mul (μ : n.Partition) (x : A n) : reg (P μ * x) = pl μ * tr μ x := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    change reg (P μ * U g) = pl μ * tr μ (U g)
    rw [tr_U, ← inv_inv g,reg_right,atG_P,psi_inv,inv_inv]
  | add x y hx hy => rw [mul_add,map_add,hx,hy,map_add,mul_add]
  | smul r x hx => rw [mul_smul_comm,map_smul,hx,map_smul,smul_eq_mul,smul_eq_mul,
      mul_left_comm]

@[simp] theorem dag_P (μ : n.Partition) : dag (P μ) = P μ := by
  rw [P,map_sum]
  refine Fintype.sum_equiv (Equiv.inv (SG n)) _ _ ?_
  intro g
  change _ = (pl μ * psi μ (g⁻¹).cycleType) • U g⁻¹
  rw [map_smul,dag_U,psi_inv]

theorem P_comm (μ : n.Partition) (x : A n) : Commute (P μ) x := by
  apply ext
  intro g
  rw [← reg_right _ g,← reg_right _ g,mul_assoc,reg_P_mul,mul_assoc x,reg_comm x,
    mul_assoc,reg_P_mul,tr_comm μ x]

theorem tr_P (μ ν : n.Partition) : tr μ (P ν) = if ν = μ then 1 else 0 := by
  rw [P, map_sum]
  have h := indicator ν μ
  rw [eval,eval_indicator,← pl_rep,mul_sum] at h
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro g _
  rw [map_smul,smul_eq_mul,tr_U,mul_assoc,psi,psi,modeScore_cycle,modeScore_cycle]

theorem sum_P (n : ℕ) : ∑ μ : n.Partition, P μ = 1 := by
  apply ext
  intro g
  rw [map_sum, ← map_one (U (G := SG n)), atG_U]
  apply Complex.ofReal_injective
  simp only [atG_P,Complex.ofReal_sum,Complex.ofReal_mul,pl_weight,psi_g,
    apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero]
  simp only [eq_comm (a := (1 : SG n))]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  apply mul_left_cancel₀ hn
  rw [mul_sum, mul_ite, mul_one, mul_zero, ← regular_shapes]
  apply sum_congr rfl
  intro μ _
  have hd : (degree μ : ℂ) ≠ 0 := by exact_mod_cast (degree_pos μ).ne'
  rw [weight,characterRatio,X_one,Fintype.card_perm,Fintype.card_fin]
  field_simp


theorem tr_orbit (μ : n.Partition) (x y : A n) :
    ∑ g : SG n, tr μ (y * (U g * x * U g⁻¹)) =
      (Fintype.card (SG n) : ℝ) * tr μ x * tr μ y := by
  induction x using MonoidAlgebra.induction_on with
  | of a =>
    induction y using MonoidAlgebra.induction_on with
    | of b =>
      change (∑ g : SG n, tr μ (U b * (U g * U a * U g⁻¹))) =
        (Fintype.card (SG n) : ℝ) * tr μ (U a) * tr μ (U b)
      apply Complex.ofReal_injective
      simp only [← map_mul U,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
        tr_U_score]
      have he := sum_char_conj_mul (S μ) a b
      unfold score at he ⊢
      rw [← sum_div, he, mul_div_assoc]
    | add x y hx hy =>
      simp only [add_mul,map_add,sum_add_distrib,hx,hy,mul_add]
    | smul r x hx =>
      simp only [smul_mul_assoc,map_smul,smul_eq_mul,← mul_sum,hx]
      ring
  | add x y hx hy => simp only [mul_add,add_mul,map_add,sum_add_distrib,hx,hy]
  | smul r x hx =>
    simp only [mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul,← mul_sum,hx]
    ring

theorem tr_central (μ : n.Partition) {x : A n} (hc : ∀ z, Commute x z) (y : A n) :
    tr μ (x*y) = tr μ x * tr μ y := by
  have he := tr_orbit μ x y
  have ht (g : SG n) : U g * x * U g⁻¹ = x := by
    rw [← (hc _).eq,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
  simp only [ht,sum_const,card_univ,nsmul_eq_mul,mul_assoc] at he
  rw [(hc y).eq]
  exact mul_left_cancel₀ (by positivity : (Fintype.card (SG n) : ℝ) ≠ 0) he

theorem P_central (μ : n.Partition) {x : A n} (hc : ∀ z, Commute x z) :
    P μ * x = tr μ x • P μ := by
  apply ext
  intro g
  rw [← reg_right _ g,← reg_right _ g,smul_mul_assoc,map_smul,smul_eq_mul,
    mul_assoc,reg_P_mul,tr_central μ hc,reg_P_mul,mul_left_comm]

@[simp] theorem P_sq (μ : n.Partition) : P μ * P μ = P μ := by
  rw [P_central μ (P_comm μ),tr_P,ite_eq_left rfl,one_smul]

theorem P_proj (μ : n.Partition) : Proj (P μ) := ⟨dag_P _,P_sq _⟩

theorem P_orth {μ ν : n.Partition} (h : μ ≠ ν) : P μ * P ν = 0 := by
  rw [P_central μ (P_comm ν),tr_P,ite_eq_right (Ne.symm h),zero_smul]

theorem reg_decomp (x : A n) : reg x = ∑ μ : n.Partition, pl μ * tr μ x := by
  simp_rw [← reg_P_mul,← map_sum,← Finset.sum_mul,sum_P,one_mul]

theorem tr_nonneg (μ : n.Partition) (x : A n) : 0 ≤ tr μ (x * dag x) := by
  have h := reg_nonneg (P μ*x)
  rw [dag_mul, dag_P,← mul_assoc,mul_assoc (P μ) x,reg_sandwich (P_proj _),
    reg_P_mul] at h
  exact nonneg_of_mul_nonneg_right h (pl_pos μ)

end OrdinaryLieb.Exchange
