module
public import OrdinaryLieb.ExteriorFeedback

/-! Initial conditions for the comparison. In particular the first
unobserved-field variance is determined by one transposition trace. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Finset Young Equiv
variable {m n : ℕ}

theorem R_small (Λ : n.Partition) (h : m ≤ n) (hs : m ≤ 1) : R Λ m = 1 := by
  obtain ⟨s,_,he⟩ := exists_subset_card_eq
    (s := univ (α := Fin n)) (n := m) (by simpa using h)
  rw [← he,← R_subgroup,sum_eq_single_of_mem 1 (mem_univ _)]
  · simp
  intro σ _ hn
  rw [ite_eq_right]
  intro ha
  have hi := card_le_card ha
  have ht := Perm.two_le_card_supportFinset_of_ne_one hn
  omega

theorem x_zero (Λ : n.Partition) (h : 0 < n) : x Λ 0 = 0 := by
  rw [x,R_small Λ h le_rfl,R_small Λ (Nat.zero_le n) (by decide),div_one,sub_self]

theorem P_small (ν : m.Partition) [Unique m.Partition] : P ν = 1 := by
  have he := sum_P m
  rw [Fintype.sum_unique] at he
  exact (congrArg P (Subsingleton.elim ν _)).trans he

theorem first_field (Λ : n.Partition) (hl : 1 ≤ n) (ν : Nat.Partition 1)
    (ρ : Nat.Partition 0) :
    (n:ℝ)*y Λ hl ν ρ = 2*(contentSum Λ:ℝ) := by
  have ht : tagE hl ρ ν = 1 := by rw [tagE,E,P_small ν,P_small ρ,map_one,one_mul,map_one]
  have hj : J 0 = 0 := by rw [J,Z,Fin.sum_univ_castSucc]; simp
  rw [y,observe,ht,cond_def,tr_one,inv_one,one_mul,one_mul,Y,hj,map_zero,sub_zero,tr_Z]

theorem y2_first (Λ : n.Partition) (hl : 1 ≤ n) :
    (n:ℝ)^2 * y2 Λ hl = (2*(contentSum Λ:ℝ))^2 := by
  rw [y2,← edge_mul]
  refine Eq.trans ?_ (edge_const Λ hl _)
  exact edge_congr fun ν _ ρ _ => by rw [← mul_pow,first_field]

theorem x_one (Λ : n.Partition) (hl : 2 ≤ n) :
    (n:ℝ)^2 * (n-1:ℝ)^2 * x Λ 1 = (2*(contentSum Λ:ℝ))^2 := by
  rw [← y2_first Λ (prev hl),mul_assoc]
  have he := first_ratio Λ hl
  simpa only [Nat.cast_zero,zero_add,one_mul] using congrArg ((n:ℝ)^2 * ·) he

end OrdinaryLieb.Exchange
