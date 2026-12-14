module
public import OrdinaryLieb.ShorterPair

/-! The matrix element with both endpoint types resolved. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young YoungDiagram
open scoped Classical
variable {l m n : ℕ} {α : l.Partition} {μ : m.Partition} {ν : (n+1).Partition}
  {β : (l+1).Partition} {ξ : n.Partition}

theorem init_field (a : l ≤ n) :
    blockSwap l (n+1) * (∑ j : Fin l, T (Fin.last n) (j.castLE (show l ≤ n+1 by omega))) =
    incl (Nat.succ_le_succ a) (J l) * blockSwap l (n+1) := by
  rw [J,Z,Fin.sum_univ_castSucc,T_diag,add_zero,map_sum,sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [incl_T,blockSwap,U_T,matching_last a,matching_fixes l (n+1) (i.castLE (show l ≤ n+1 by omega)) i.isLt]
  rfl

theorem edge_shift {p : A (n+1)} (k : l+1 ≤ n+1)
    (he : p * incl (show l ≤ n+1 by omega) (P α) = p) (β : (l+1).Partition) :
    p * incl k (P β)*incl k (J l) = c α β • (p*incl k (P β)) := by
  have hh : p * incl k (E α β) = p * incl k (P β) := by
    rw [E, (P_comm _ _).eq,map_mul,nextAlg,incl_comp,← mul_assoc,he]
  rw [← hh,mul_assoc,← map_mul,E_J,map_smul,mul_smul_comm]

theorem last_shift {p : A (n+1)} (he : P ν * p = p) (ξ : n.Partition) :
    J n * nextAlg (P ξ) * p = c ξ ν • (nextAlg (P ξ) * p) := by
  have hh : E ξ ν * p = nextAlg (P ξ) * p := by
    rw [E,(P_comm _ _).eq,mul_assoc,he]
  rw [mul_assoc,← hh,← mul_assoc,J_E,smul_mul_assoc]

namespace Duo
variable (d : Duo α μ ν) (h : m ≤ n) (β : (l+1).Partition) (ξ : n.Partition)

def leftEnd := incl d.hi (incl (d.gap h) (P β)) * blockSwap l (n+1)

def resolved : A (n+1) →ₗ[ℝ] ℝ where
  toFun x := observeLine d.p (d.leftEnd h β * x * nextAlg (P ξ))
  map_add' _ _ := by rw [mul_add,add_mul,map_add]
  map_smul' _ _ := by
    rw [mul_smul_comm,smul_mul_assoc,map_smul,RingHom.id_apply]

theorem resolved_eq (x : A (n+1)) :
    d.resolved h β ξ x = reg ((d.p*d.leftEnd h β)*x*(nextAlg (P ξ)*d.p)) / reg d.p := by
  change observeLine _ _ = _
  rw [← observeLine_insert d.proj,observeLine_eq]
  simp only [mul_assoc]

theorem resolved_one :
    d.resolved h β ξ 1 = observeLine d.p (d.leftEnd h β * nextAlg (P ξ)) := by
  change observeLine _ _ = _
  rw [mul_one]

theorem resolved_last :
    d.resolved h β ξ (J n) = c ξ ν * d.resolved h β ξ 1 := by
  rw [d.resolved_eq,d.resolved_eq,mul_one,mul_assoc,← mul_assoc (J n),
    last_shift d.line.terminal,mul_smul_comm,map_smul,smul_eq_mul,mul_div_assoc]

theorem resolved_init :
    d.resolved h β ξ (∑ j : Fin l, T (Fin.last n) (j.castLE (d.lo.trans d.hi))) =
    c α β * d.resolved h β ξ 1 := by
  have a : l ≤ n := d.lo.trans h
  rw [d.resolved_eq,d.resolved_eq,mul_one,leftEnd,incl_comp,← mul_assoc d.p (incl _ _),
    mul_assoc _ (blockSwap _ _),init_field a,← mul_assoc (d.p * _),
    edge_shift _ d.line.initial,smul_mul_assoc,smul_mul_assoc,
    map_smul,smul_eq_mul,mul_div_assoc]

theorem resolved_zero (hz : firstMass (d.gap h) α μ β = 0) :
    d.resolved h β ξ 1 = 0 := by
  have hh := d.old_obs (incl (d.gap h) (P β))
  have ht := observeLine_vanish d.proj (((P_proj β).map _).map _) (hh.trans hz)
  change d.p * incl d.hi (incl (d.gap h) (P β)) = 0 at ht
  rw [d.resolved_eq,leftEnd,← mul_assoc d.p (incl _ _),ht,zero_mul,zero_mul,zero_mul,map_zero,zero_div]

theorem resolved_sum :
    ∑ β ∈ firsts α μ, d.resolved h β ξ 1 = lastMass h μ ν ξ * d.overlap := by
  have hh : ∑ β ∈ firsts α μ, d.p*incl d.hi (incl (d.gap h) (P β))=d.p := by
    simp only [p,pairProj,mul_assoc,← map_mul,← mul_sum,← map_sum,
      (strip_line d.lo d.old).sum_sub (Nat.le_succ l) (d.gap h) (fun _ => first_iff)]
  simp only [d.resolved_one,leftEnd,observeLine_eq,← mul_assoc,← sum_div,← map_sum,← sum_mul,hh]
  have he := d.swap_fresh (fixed_P h ξ)
  rw [observeLine_eq,← mul_assoc] at he
  exact he

end Duo
end OrdinaryLieb.Exchange
