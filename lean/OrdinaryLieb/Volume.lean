module
public import OrdinaryLieb.Multichains
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm

/-! The volume of a skew diagram is its number of standard fillings
divided by the factorial of the number of boxes. It inherits the
four functions inequality from weak paths by dilation. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Chains
open Finset YoungDiagram Young Filter
open scoped Classical Topology
variable {x y u v : YoungDiagram}

def volume (x y : YoungDiagram) : ℝ :=
  strict (y.card-x.card) x y / (y.card-x.card).factorial

theorem volume_eq {m n : ℕ} (ν : m.Partition) (Λ : n.Partition) (h : m ≤ n) :
    volume (ofPartition ν) (ofPartition Λ) = (paths ν Λ:ℝ)/(n-m).factorial := by
  rw [volume,card_ofPartition,card_ofPartition,strict_paths ν Λ h]

theorem binomial_limit {i k : ℕ} (h : i ≤ k) :
    Tendsto (fun d : ℕ => (d.choose i:ℝ) * (1/(d:ℝ))^k) atTop
      (𝓝 (if i=k then 1/(i.factorial:ℝ) else 0)) := by
  have hf := ProbabilityTheory.tendsto_choose_mul_pow_atTop (p := fun d => 1/(d:ℝ))
    (r := 1) i (by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop 0] with d hd
      field_simp)
  rw [one_pow] at hf
  rcases h.eq_or_lt with rfl | hl
  · simpa only [ite_true] using hf
  rw [ite_eq_right hl.ne]
  have he := hf.mul (tendsto_one_div_atTop_nhds_zero_nat.pow (k-i))
  rw [zero_pow (by omega : k-i ≠ 0),mul_zero] at he
  simpa only [mul_assoc,← pow_add,Nat.add_sub_of_le h] using he

theorem limit (h : x ≤ y) :
    Tendsto (fun d : ℕ => weak d x y * (1/(d:ℝ))^(y.card-x.card)) atTop
      (𝓝 (volume x y)) := by
  let k := y.card-x.card
  have hN : y.card ≤ x.card+k := by unfold k; omega
  have he := tendsto_finsetSum (range (k+1)) (fun i hi =>
    (binomial_limit (Nat.le_of_lt_succ (mem_range.mp hi))).mul_const (strict i x y))
  have eq : (∑ i ∈ range (k+1), (if i=k then 1/(i.factorial:ℝ) else 0)*strict i x y)
      = volume x y := by
    simp only [ite_mul,zero_mul,sum_ite_eq',mem_range,Nat.lt_succ_self,ite_true]
    unfold volume k
    ring
  rw [eq] at he
  apply he.congr'
  refine Eventually.of_forall fun d => ?_
  dsimp
  rw [expand d k h hN,sum_mul]
  exact sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem rank_balance (x u : YoungDiagram) :
    (x ⊓ u).card + (x ⊔ u).card = x.card + u.card := by
  simp only [YoungDiagram.card,cells_inf,cells_sup,add_comm (x.cells ∩ u.cells).card,
    card_union_add_card_inter]

theorem volume_modular (h : x ≤ y) (k : u ≤ v) :
    volume x y * volume u v ≤ volume (x ⊓ u) (y ⊓ v) * volume (x ⊔ u) (y ⊔ v) := by
  have ha := inf_le_inf h k
  have hb := sup_le_sup h k
  apply le_of_tendsto_of_tendsto ((limit h).mul (limit k)) ((limit ha).mul (limit hb))
  refine Eventually.of_forall fun d => ?_
  have hh : (y.card - x.card) + (v.card - u.card) =
      ((y ⊓ v).card - (x ⊓ u).card) + ((y ⊔ v).card - (x ⊔ u).card) := by
    have := rank_balance x u
    have := rank_balance y v
    have := rank_le h
    have := rank_le k
    have := rank_le ha
    have := rank_le hb
    omega
  dsimp
  rw [mul_mul_mul_comm,mul_mul_mul_comm (weak d (x ⊓ u) _),← pow_add,← pow_add,hh]
  exact mul_le_mul_of_nonneg_right (weak_modular ..) (by positivity)

end OrdinaryLieb.Chains
