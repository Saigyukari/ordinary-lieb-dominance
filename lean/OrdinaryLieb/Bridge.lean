module
public import OrdinaryLieb.Transport

/-! The ordinary bridge law and a likelihood ratio weighted by the
number of unused labels. Impossible steps get weight zero. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
variable {m n : ℕ}

def bridge (Λ : n.Partition) (ν : m.Partition) (μ : (m+1).Partition) : ℝ :=
  (paths μ Λ : ℝ) / paths ν Λ

def W (Λ : n.Partition) (ν : m.Partition) (μ : (m+1).Partition) : ℝ :=
  (n-m:ℝ) * bridge Λ ν μ / up ν μ

theorem up_pos {ν : m.Partition} {μ : (m+1).Partition} (h : μ ∈ children ν) :
    0 < up ν μ := by
  rw [up_edge (mem_parents.mpr (mem_children.mp h))]
  exact div_pos (pos μ) (mul_pos (by positivity) (pos ν))

theorem down_pos {ν : m.Partition} {μ : (m+1).Partition} (h : ν ∈ parents μ) :
    0 < down μ ν := by rw [down_edge h]; exact div_pos (pos ν) (pos μ)

theorem mass_pos {Λ : n.Partition} {ν : m.Partition} (h : paths ν Λ ≠ 0) :
    0 < down Λ ν := div_pos (mul_pos (pos ν) (by exact_mod_cast Nat.pos_of_ne_zero h)) (pos Λ)

theorem bridge_total {Λ : n.Partition} {ν : m.Partition} (h : m < n) (hp : paths ν Λ ≠ 0) :
    ∑ μ ∈ children ν, bridge Λ ν μ = 1 := by
  unfold bridge
  rw [← sum_div,← Nat.cast_sum,← paths_first _ _ h]
  exact div_self (by exact_mod_cast hp)

theorem step_mass {Λ : n.Partition} {ν : m.Partition} (hp : paths ν Λ ≠ 0)
    {μ : (m+1).Partition} (h : μ ∈ children ν) :
    down Λ ν * bridge Λ ν μ = down Λ μ * down μ ν := by
  have hd : (paths ν Λ : ℝ) ≠ 0 := by exact_mod_cast hp
  have hn := (pos μ).ne'
  rw [down_edge (mem_parents.mpr (mem_children.mp h)),bridge, down,down]
  field_simp

theorem rate_mass (Λ : n.Partition) {ν : m.Partition} {μ : (m+1).Partition}
    (h : μ ∈ children ν) : up ν μ * W Λ ν μ = (n-m:ℝ) * bridge Λ ν μ := by
  rw [W,mul_div_cancel₀ _ (up_pos h).ne']

theorem rate_norm {Λ : n.Partition} {ν : m.Partition} (h : m < n) (hp : paths ν Λ ≠ 0) :
    mean ν (W Λ ν) = (n-m:ℝ) := by
  rw [mean,sum_congr rfl (fun _ hμ => rate_mass Λ hμ),← mul_sum,bridge_total h hp,mul_one]

theorem W_nonneg (h : m ≤ n) (Λ : n.Partition) (ν : m.Partition) (μ : (m+1).Partition) :
    0 ≤ W Λ ν μ := by
  have ht : (0:ℝ) ≤ n-m := sub_nonneg.mpr (by exact_mod_cast h)
  unfold W bridge up
  positivity

theorem W_pos (h : m < n) {Λ : n.Partition} {ν : m.Partition} {μ : (m+1).Partition}
    (hm : μ ∈ children ν) (hp : paths μ Λ ≠ 0) : 0 < W Λ ν μ := by
  have hl : (0:ℝ) < n-m := sub_pos.mpr (by exact_mod_cast h)
  have hu := up_pos hm
  have hn : 0 < paths ν Λ := by
    rw [paths_first ν Λ h]
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨μ,hm,Nat.pos_of_ne_zero hp⟩
  have hp' := Nat.pos_of_ne_zero hp
  unfold W bridge
  positivity

def weighted (Λ : n.Partition) (h : m+1 ≤ n) (ν : m.Partition) (y : A n)
    (μ : (m+1).Partition) := W Λ ν μ * observe Λ h μ y ν

theorem weighted_trace {Λ : n.Partition} (h : m+1 ≤ n) {ν : m.Partition}
    (hp : paths ν Λ ≠ 0) (y : A n) {μ : (m+1).Partition} (hμ : μ ∈ children ν) :
    down Λ ν * (up ν μ * weighted Λ h ν y μ) =
      (n-m:ℝ) * tr Λ (tagE h ν μ * y) := by
  rw [weighted,← mul_assoc (up ν μ), rate_mass Λ hμ,← mul_assoc, mul_left_comm (down Λ ν),
    step_mass hp hμ,mul_assoc,tag_mul]

theorem weighted_coeff {Λ : n.Partition} (h : m+2 ≤ n) {ν : (m+1).Partition}
    (hp : paths ν Λ ≠ 0) {f : Fin n → A n} (hf : Cov f)
    {ρ : m.Partition} (hρ : ρ ∈ parents ν) :
    coeff ν (weighted Λ h ν (f (marked h))) ρ =
      observe Λ (prev h) ν (f (marked (prev h)) * Y (prev h)) ρ := by
  have hd := mul_pos (mass_pos hp) (down_pos hρ)
  apply mul_left_cancel₀ hd.ne'
  rw [tag_mul,transport Λ h ρ ν hf,coeff,mul_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro μ hμ
  rw [mul_comm (down Λ ν),mul_assoc (down ν ρ),← mul_assoc (down Λ ν),
    weighted_trace h hp _ hμ,Nat.cast_add,Nat.cast_one]
  ring

end OrdinaryLieb.Exchange
