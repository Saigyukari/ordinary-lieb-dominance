module
public import OrdinaryLieb.ExchangeEndpoints

/-! The matched block and symmetric insertion terms. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young YoungDiagram
open scoped Classical
variable {l m n : ℕ} {α : l.Partition} {μ : m.Partition} {ν : (n+1).Partition}
  {β : (l+1).Partition} {ξ : n.Partition}

namespace Duo
variable (d : Duo α μ ν) (h : m ≤ n) (β : (l+1).Partition) (ξ : n.Partition)

theorem selected_sym (x : A m) :
    SymmetricOn (incl d.hi x*d.p) (unseen d.hi) := by
  constructor
  · intro g hg
    rw [← mul_assoc,← (hg.fixes.comm _ _).eq,mul_assoc,d.sym_fresh.left _ hg]
  intro g hg
  rw [mul_assoc,d.sym_fresh.right _ hg]

theorem left_inv {g : SG (n+1)} (hg : Inside (segment d.lo d.hi) g) :
    d.p * d.leftEnd h β * U g = d.p * d.leftEnd h β := by
  have he := match_transport (matching_cross _ _ d.size)
    (d.selected_sym (incl (d.gap h) (P β))) hg.inv
  simpa only [leftEnd,dag_mul,d.proj.self,dag_U,dag_incl,inv_inv,dag_P,blockSwap_self,
    mul_assoc] using congrArg dag he

include h in
theorem right_inv {g : SG (n+1)} (hg : Inside (segment d.lo d.hi) g) :
    U g*(nextAlg (P ξ)*d.p) = nextAlg (P ξ)*d.p := by
  obtain ⟨v,_,he⟩ := inside_segment _ _ hg
  have hc : Commute (nextAlg (P ξ)) (U g) := by rw [← he,← incl_U];exact fixed_P h ξ _
  rw [← mul_assoc,← hc.eq,mul_assoc,d.sym_old.left _ hg]

theorem right_small {g : SG (n+1)} (hg : Inside ((unseen d.hi).erase (Fin.last n)) g) :
    U g*(nextAlg (P ξ)*d.p) = nextAlg (P ξ)*d.p := by
  have hh : g (Fin.last n) = Fin.last n := hg _ (notMem_erase _ _)
  obtain ⟨v,he⟩ := extend_surj (Nat.le_succ n) (g := g) fun i hi => by
    have h' : i = Fin.last n := Fin.ext (by rw [Fin.val_last];omega)
    rw [h',hh]
  have hc : Commute (nextAlg (P ξ)) (U g) := by rw [← he,← incl_U];exact (P_comm _ _).map _
  rw [← mul_assoc,← hc.eq,mul_assoc,d.sym_fresh.left _ (hg.mono (erase_subset _ _))]

theorem resolved_constant {i j : Fin (n+1)} (hi : i ∈ segment d.lo d.hi)
    (hj : j ∈ segment d.lo d.hi) :
    d.resolved h β ξ (T (Fin.last n) i) = d.resolved h β ξ (T (Fin.last n) j) := by
  have hg := Inside.swap hi hj
  have he : swap i j (Fin.last n) = Fin.last n := hg _ (by rw [mem_segment,Fin.val_last];omega)
  have ht := U_T (swap i j) (Fin.last n) i
  rw [he,swap_apply_left] at ht
  rw [d.resolved_eq,d.resolved_eq]
  conv_lhs =>
    lhs;arg 2;lhs;lhs;rw [← d.left_inv h β hg]
  rw [mul_assoc _ (U _),ht,mul_assoc _ (_ * U _),mul_assoc _ (U _),d.right_inv h ξ hg,← mul_assoc]

theorem resolved_old (hb : β ∈ firsts α μ) (ht : ξ ∈ lasts μ ν) :
    d.resolved h β ξ (∑ i ∈ unseen d.lo, T (Fin.last n) (i.castLE d.hi)) =
    (m-l:ℝ) * ((d.shorter hb ht h).overlap * (lastMass h μ ν ξ * firstMass (d.gap h) α μ β)) := by
  have a : l < n := lt_of_lt_of_le (d.gap h) h
  let b := marked (Nat.succ_le_succ a.le)
  have he : b ∈ segment d.lo d.hi :=
    (mem_segment _ _ _).mpr ⟨le_rfl,d.gap h⟩
  rw [map_sum,sum_tail d.lo (i := marked (d.gap h)) (fun j hj =>
    d.resolved_constant h β ξ (mem_image.mpr ⟨j,(mem_unseen _ _).mpr hj,rfl⟩) he)]
  change _ * observeLine d.p (d.leftEnd h β * T (Fin.last n) b * nextAlg (P ξ)) = _
  rw [leftEnd,mul_assoc _ (blockSwap _ _),blockSwap_step a,d.peeled h hb ht]

theorem resolved_fresh :
    d.resolved h β ξ (∑ j ∈ unseen d.hi, T (Fin.last n) j) =
    (n+1-m:ℝ) * (lastMass h μ ν ξ * (d.overlap * firstMass (d.gap h) α μ β)) -
      d.resolved h β ξ 1 := by
  have he : Fin.last n ∈ unseen d.hi := (mem_unseen _ _).mpr h
  have hh := insert_field he (fun _ hg => d.right_small ξ hg)
  have hu := d.swap_pair (incl (d.gap h) (P β)) (fixed_P h ξ)
  rw [← observeLine_insert d.proj,observeLine_eq] at hu
  rw [d.resolved_eq,d.resolved_eq,mul_one,mul_assoc,hh,mul_sub,mul_smul_comm,map_sub,map_smul,
    smul_eq_mul,card_unseen,Nat.cast_sub d.hi,Nat.cast_add,Nat.cast_one,sub_div,mul_div_assoc]
  congr 2
  change _ = observeLine (strip _ μ ν) _ * (_ * observeLine (strip _ α μ) _)
  rw [← hu]
  simp only [leftEnd,mul_assoc]

end Duo
end OrdinaryLieb.Exchange
