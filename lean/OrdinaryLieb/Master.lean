module
public import OrdinaryLieb.Bridge

/-! The exact rule for a transported observable, including the constant
coefficient and every nonconstant coefficient of the conditional field. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
variable {m n : ℕ}

def avg (ν : (m+1).Partition) (f : m.Partition → ℝ) :=
  ∑ ρ ∈ parents ν, down ν ρ * f ρ

def mark (Λ : n.Partition) (h : m+1 ≤ n) (ν : (m+1).Partition)
    (f : Fin n → A n) : m.Partition → ℝ := observe Λ h ν (f (marked h))

theorem avg_one (ν : (m+1).Partition) : avg ν (fun _ => 1) = 1 := by
  have he := ell_total ν
  simp only [ell,← mul_sum] at he
  simp only [avg,mul_one]
  exact (mul_eq_left₀ (by positivity : (m+1:ℝ) ≠ 0)).mp he

theorem avg_mark (Λ : n.Partition) (h : m+1 ≤ n) (ν : (m+1).Partition)
    (f : Fin n → A n) :
    down Λ ν * avg ν (mark Λ h ν f) = tr Λ (incl h (P ν) * f (marked h)) := by
  rw [avg,mul_sum]
  simp only [mark,← mul_assoc,tag_mul,tagE,← map_sum,← sum_mul,sum_parents]

theorem observed_total (Λ : n.Partition) (h : m+1 ≤ n) (ν : (m+1).Partition)
    {f : Fin n → A n} (hf : Cov f) :
    ∑ i : Fin (m+1), tr Λ (incl h (P ν) * f (i.castLE h)) =
      (m+1:ℝ) * (down Λ ν * avg ν (mark Λ h ν f)) := by
  have e (i : Fin (m+1)) :
      tr Λ (incl h (P ν) * f (i.castLE h)) = tr Λ (incl h (P ν) * f (marked h)) :=
    tr_exchange _ _ _ (T_with_incl h i (Fin.last m) (P_comm ν)) hf
  simp_rw [e]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,avg_mark]

theorem remaining_total (Λ : n.Partition) (h : m+2 ≤ n) (ν : (m+1).Partition)
    {f : Fin n → A n} (hf : Cov f) :
    (n-(m+1):ℝ) * tr Λ (incl (prev h) (P ν) * f (marked h)) =
      down Λ ν * ((n:ℝ) * tr Λ (f (marked h)) -
        (m+1:ℝ) * avg ν (mark Λ (prev h) ν f)) := by
  have e (j : Fin n) (hj : m+1 ≤ j.val) :
      tr Λ (incl (prev h) (P ν) * f j) =
      tr Λ (incl (prev h) (P ν) * f (marked h)) :=
    tr_exchange Λ j (marked h) (T_beyond _ j _ hj le_rfl _).symm hf
  have ht := sum_split (prev h) (fun i => tr Λ (incl (prev h) (P ν) * f i))
  rw [sum_tail _ (i := marked h) e,Nat.cast_add,Nat.cast_one,
    observed_total Λ _ _ hf, ← map_sum, ← mul_sum, tr_comm, tr_central Λ hf.sum,
    tr_sum _ hf (marked h),tr_incl_P] at ht
  rw [eq_sub_iff_add_eq.mpr ht.symm]
  ring

theorem weighted_mean {Λ : n.Partition} (h : m+2 ≤ n) {ν : (m+1).Partition}
    (hp : paths ν Λ ≠ 0) {f : Fin n → A n} (hf : Cov f) :
    mean ν (weighted Λ h ν (f (marked h))) =
      (n:ℝ) * tr Λ (f (marked h)) - (m+1:ℝ) * avg ν (mark Λ (prev h) ν f) := by
  apply mul_left_cancel₀ (mass_pos hp).ne'
  rw [mean,mul_sum,← remaining_total Λ h ν hf,
    sum_congr rfl (fun μ hμ => weighted_trace h hp _ hμ)]
  simp only [tagE,Nat.cast_add,Nat.cast_one,← mul_sum,← map_sum,← sum_mul,
    sum_children,incl_prev]

/-- The one-step identity for every permutation-covariant field. -/
theorem master {Λ : n.Partition} (h : m+2 ≤ n) {ν : (m+1).Partition}
    (hp : paths ν Λ ≠ 0) {f : Fin n → A n} (hf : Cov f)
    {μ : (m+2).Partition} (hμ : μ ∈ children ν) :
    W Λ ν μ * mark Λ h μ f ν =
      (n:ℝ) * tr Λ (f (marked h)) - (m+1:ℝ) * avg ν (mark Λ (prev h) ν f) +
      ∑ ρ ∈ parents ν, ell ρ ν *
        observe Λ (prev h) ν (f (marked (prev h)) * Y (prev h)) ρ * K ρ ν μ := by
  refine (interpolate hμ (weighted Λ h ν (f (marked h)))).trans ?_
  rw [weighted_mean h hp hf]
  congr 1
  exact sum_congr rfl fun _ hρ => by rw [weighted_coeff h hp hf hρ]

theorem observe_one {Λ : n.Partition} (h : m+1 ≤ n) {ν : (m+1).Partition}
    (hp : paths ν Λ ≠ 0) {ρ : m.Partition} (hρ : ρ ∈ parents ν) :
    observe Λ h ν 1 ρ = 1 :=
  cond_one Λ (p := tagE h ρ ν) (by rw [tag_tr]; exact (mul_pos (mass_pos hp) (down_pos hρ)).ne')

theorem weighted_one (Λ : n.Partition) (h : m+1 ≤ n) (ν : m.Partition)
    {μ : (m+1).Partition} (hμ : μ ∈ children ν) : weighted Λ h ν 1 μ = W Λ ν μ := by
  by_cases ht : paths μ Λ = 0
  · simp [weighted,W,bridge,ht]
  rw [weighted,observe_one h ht (mem_parents.mpr (mem_children.mp hμ)),mul_one]

end OrdinaryLieb.Exchange
