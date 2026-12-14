module
public import OrdinaryLieb.Master

/-! Local moments. At the two ends of a compressed product the
observed field can be replaced by its content eigenvalue. There is
no commutation assumption on the observed and total fields. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
variable {n m : ℕ}

def d (Λ : n.Partition) (h : m+1 ≤ n) (ν : (m+1).Partition) := mark Λ h ν Z
def y (Λ : n.Partition) (h : m+1 ≤ n) (ν : (m+1).Partition) := observe Λ h ν (Y h)
def v (Λ : n.Partition) (h : m+1 ≤ n) (ν : (m+1).Partition) :=
  observe Λ h ν (Z (marked h) * Z (marked h))
def B (Λ : n.Partition) (h : m+1 ≤ n) (ν : (m+1).Partition) :=
  observe Λ h ν (Y h * Y h)
def variance (Λ : n.Partition) (h : m+1 ≤ n) (ν : (m+1).Partition) (ρ : m.Partition) :=
  v Λ h ν ρ - d Λ h ν ρ ^ 2

variable {Λ : n.Partition} {ν : (m+1).Partition} {ρ : m.Partition}

theorem y_eq (h : m+1 ≤ n) (hp : paths ν Λ ≠ 0) (hρ : ρ ∈ parents ν) :
    y Λ h ν ρ = d Λ h ν ρ - c ρ ν := by
  have he := cond_left Λ (tag_J h ρ ν) 1
  rw [mul_one,show cond Λ (tagE h ρ ν) 1 = 1 from observe_one h hp hρ,mul_one] at he
  rw [y,Y,observe,map_sub,he]
  rfl

theorem zy_eq (Λ : n.Partition) (h : m+1 ≤ n) (ν : (m+1).Partition) (ρ : m.Partition) :
    observe Λ h ν (Z (marked h) * Y h) ρ = B Λ h ν ρ + c ρ ν * y Λ h ν ρ := by
  have he : B Λ h ν ρ =
      observe Λ h ν (Z (marked h) * Y h) ρ - c ρ ν * y Λ h ν ρ := by
    rw [B,observe]
    rw [show Y h * Y h = (Z (marked h) - incl h (J m)) * Y h from rfl,sub_mul,map_sub,cond_left Λ (tag_J _ _ _)]
    rfl
  exact (sub_eq_iff_eq_add.mp he.symm)

theorem B_eq (h : m+1 ≤ n) (hp : paths ν Λ ≠ 0) (hρ : ρ ∈ parents ν) :
    B Λ h ν ρ = variance Λ h ν ρ + y Λ h ν ρ ^ 2 := by
  have he := zy_eq Λ h ν ρ
  have he' : observe Λ h ν (Z (marked h) * Y h) ρ = v Λ h ν ρ - c ρ ν * d Λ h ν ρ := by
    rw [Y,mul_sub,observe,map_sub,cond_right Λ (J_tag _ _ _)]
    rfl
  rw [he',y_eq h hp hρ] at he
  rw [y_eq h hp hρ,variance]
  linear_combination -he

theorem variance_nonneg (Λ : n.Partition) (h : m+1 ≤ n) (ν : (m+1).Partition)
    (ρ : m.Partition) : 0 ≤ variance Λ h ν ρ :=
  sub_nonneg.mpr (cond_variance Λ (tag_proj _ _ _) (dag_Z _))

theorem coeff_W (h : m+2 ≤ n) (hp : paths ν Λ ≠ 0) (hρ : ρ ∈ parents ν) :
    coeff ν (W Λ ν) ρ = y Λ (prev h) ν ρ := by
  have he := weighted_coeff h hp Cov.one hρ
  rw [one_mul] at he
  refine Eq.trans ?_ he
  exact sum_congr rfl fun μ hμ => by rw [weighted_one Λ h ν hμ]

theorem W_eq (h : m+2 ≤ n) (hp : paths ν Λ ≠ 0) {μ : (m+2).Partition} (hμ : μ ∈ children ν) :
    W Λ ν μ = (n-(m+1):ℝ) + ∑ ρ ∈ parents ν, ell ρ ν * y Λ (prev h) ν ρ * K ρ ν μ := by
  rw [interpolate hμ (W Λ ν),rate_norm h hp,Nat.cast_add,Nat.cast_one]
  congr 1
  exact sum_congr rfl fun ρ hρ => by rw [coeff_W h hp hρ]

theorem y_forward (h : m+2 ≤ n) (hp : paths ν Λ ≠ 0) (hρ : ρ ∈ parents ν) :
    y Λ (prev h) ν ρ =
    ∑ μ ∈ children ν, (n-(m+1):ℝ) * bridge Λ ν μ * K ρ ν μ := by
  rw [← coeff_W h hp hρ, coeff]
  exact sum_congr rfl fun μ hμ => by rw [rate_mass Λ hμ,Nat.cast_add,Nat.cast_one]

theorem W_c_mean (h : m+2 ≤ n) (hp : paths ν Λ ≠ 0) :
    mean ν (fun μ => W Λ ν μ * c ν μ) = (m+1:ℝ) * avg ν (y Λ (prev h) ν) := by
  rw [parseval,mean_c,mul_zero,zero_add,avg,mul_sum]
  exact sum_congr rfl fun ρ hρ => by rw [coeff_W h hp hρ,coeff_c hρ,mul_one,ell,mul_assoc]

theorem W_c_coeff (h : m+2 ≤ n) (hp : paths ν Λ ≠ 0) (hρ : ρ ∈ parents ν) :
    coeff ν (fun μ => W Λ ν μ * c ν μ) ρ = (n-(m+1):ℝ) + c ρ ν * y Λ (prev h) ν ρ := by
  rw [← coeff_W h hp hρ,← Nat.cast_one (R := ℝ),← Nat.cast_add, ← rate_norm h hp,
    mean,coeff,coeff,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro μ hμ
  have hne := sub_ne_zero.mpr (c_ne hρ (mem_parents.mpr (mem_children.mp hμ)))
  unfold K
  field_simp
  ring

end OrdinaryLieb.Exchange
