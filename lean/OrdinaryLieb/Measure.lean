module
public import OrdinaryLieb.Loss

/-! Exact change of measure from the ordinary skew bridge to the
squared path counts. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
open scoped Classical

variable {m n : ℕ}

def wt (Λ : n.Partition) (ν : m.Partition) : ℝ := (paths ν Λ : ℝ)^2 / squares m Λ

def expect (Λ : n.Partition) (f : m.Partition → ℝ) : ℝ :=
  ∑ ν : m.Partition, wt Λ ν * f ν

def edgeMean (Λ : n.Partition) (f : m.Partition → (m+1).Partition → ℝ) :=
  expect Λ (fun μ => avg μ (fun ν => f ν μ))

def x (Λ : n.Partition) (m : ℕ) := R Λ (m+1) / R Λ m - 1

theorem R_pos (Λ : n.Partition) (h : m ≤ n) : 0 < R Λ m :=
  lt_of_lt_of_le zero_lt_one (R_one_le h Λ)

theorem squares_pos (Λ : n.Partition) (h : m ≤ n) : (0:ℝ) < squares m Λ := by
  by_contra! he
  have e := R_pos Λ h
  rw [R, le_antisymm he (by positivity), mul_zero,zero_div] at e
  exact lt_irrefl _ e

theorem ratio_x (Λ : n.Partition) (h : m ≤ n) : 1 + x Λ m =
    ((m:ℝ)+1) * (squares (m+1) Λ : ℝ) / squares m Λ := by
  have hd := (pos Λ).ne'
  have hs := (squares_pos Λ h).ne'
  have hm : (m.factorial:ℝ) ≠ 0 := by positivity
  rw [x,add_sub_cancel,R,R,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

theorem x_nonneg (Λ : n.Partition) (h : m < n) : 0 ≤ x Λ m := by
  rw [x, sub_nonneg, le_div_iff₀ (R_pos Λ h.le),one_mul]
  exact R_mono h (Nat.le_succ _) Λ

theorem wt_nonneg (Λ : n.Partition) (ν : m.Partition) : 0 ≤ wt Λ ν := by
  unfold wt
  positivity

theorem wt_total (Λ : n.Partition) (h : m ≤ n) : ∑ ν : m.Partition, wt Λ ν = 1 := by
  unfold wt
  simp_rw [← Nat.cast_pow,← sum_div,← Nat.cast_sum]
  exact div_self (squares_pos Λ h).ne'

theorem path_pos {Λ : n.Partition} {ν : m.Partition} {μ : (m+1).Partition}
    (h : m < n) (hp : paths μ Λ ≠ 0) (he : ν ∈ parents μ) : paths ν Λ ≠ 0 := by
  rw [paths_first ν Λ h]
  exact (sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨μ,mem_children.mpr (mem_parents.mp he),Nat.pos_of_ne_zero hp⟩).ne'

theorem change_law (Λ : n.Partition) (h : m < n)
    {ν : m.Partition} {μ : (m+1).Partition} (he : μ ∈ children ν) :
    wt Λ ν * (up ν μ * W Λ ν μ^2) =
      (n-m:ℝ)^2 * (1+x Λ m) * (wt Λ μ * down μ ν) := by
  have he' := mem_parents.mpr (mem_children.mp he)
  by_cases hz : paths μ Λ = 0
  · simp [wt, W, bridge,hz]
  have hd := (pos μ).ne'
  have hd' := (pos ν).ne'
  have hp : (paths ν Λ : ℝ) ≠ 0 := by exact_mod_cast path_pos h hz he'
  have hm : (m+1:ℝ) ≠ 0 := by positivity
  have hs := (squares_pos Λ h.le).ne'
  have hs' := (squares_pos Λ h).ne'
  rw [W,bridge,up_edge he',down_edge he',wt,wt,ratio_x Λ h.le]
  field_simp

theorem pair_sums {M : Type*} [AddCommMonoid M]
    (f : m.Partition → (m+1).Partition → M) :
    (∑ ν, ∑ μ ∈ children ν, f ν μ) = ∑ μ, ∑ ν ∈ parents μ, f ν μ := by
  simp only [children,parents,sum_filter]
  rw [sum_comm]

theorem change_expect (Λ : n.Partition) (h : m < n)
    (f : m.Partition → (m+1).Partition → ℝ) :
    expect Λ (fun ν => mean ν (fun μ => W Λ ν μ^2 * f ν μ)) =
    (n-m:ℝ)^2 * (1+x Λ m) * edgeMean Λ f := by
  simp only [expect,edgeMean,mean,avg,mul_sum]
  rw [← pair_sums]
  apply sum_congr rfl
  intro ν _
  apply sum_congr rfl
  intro μ hμ
  rw [← mul_assoc (up ν μ),← mul_assoc,change_law Λ h hμ]
  ring

theorem expect_congr {Λ : n.Partition} {f g : m.Partition → ℝ}
    (h : ∀ ν, paths ν Λ ≠ 0 → f ν = g ν) : expect Λ f = expect Λ g := by
  apply sum_congr rfl
  intro ν _
  by_cases he : paths ν Λ = 0
  · simp only [wt,he,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_div,zero_mul]
  rw [h ν he]

theorem expect_const (Λ : n.Partition) (h : m ≤ n) (a : ℝ) :
    expect Λ (fun _ : m.Partition => a) = a := by
  rw [expect,← sum_mul,wt_total Λ h,one_mul]

theorem expect_add (Λ : n.Partition) (f g : m.Partition → ℝ) :
    expect Λ (fun ν => f ν + g ν) = expect Λ f + expect Λ g := by
  simp only [expect,mul_add,sum_add_distrib]

theorem expect_mul (Λ : n.Partition) (a : ℝ) (f : m.Partition → ℝ) :
    expect Λ (fun ν => a * f ν) = a * expect Λ f := by
  rw [expect,expect,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem edge_const (Λ : n.Partition) (h : m < n) (a : ℝ) :
    edgeMean Λ (fun (_ : m.Partition) _ => a) = a := by
  simp only [edgeMean,avg_const,expect_const Λ h]

end OrdinaryLieb.Exchange
