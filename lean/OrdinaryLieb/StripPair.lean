module
public import OrdinaryLieb.StripMatching

/-! The pair of Pieri lines, its block symmetries and the compression of
a matched swap. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young YoungDiagram
open scoped Classical
variable {l m n : ℕ} {α : l.Partition} {μ : m.Partition} {ν : n.Partition}

structure Duo (α : l.Partition) (μ : m.Partition) (ν : n.Partition) : Prop where
  lo : l ≤ m
  hi : m ≤ n
  size : l+n=m+m
  old : Horizontal α μ
  fresh : Horizontal μ ν

def pairProj (k : l ≤ m) (h : m ≤ n) (α : l.Partition) (μ : m.Partition) (ν : n.Partition) :=
  strip h μ ν * incl h (strip k α μ)

namespace Duo
variable (d : Duo α μ ν)
def p := pairProj d.lo d.hi α μ ν
def overlap := observeLine d.p (blockSwap l n)
theorem line : Line (d.lo.trans d.hi) α ν d.p :=
  (strip_line d.lo d.old).compose (strip_line d.hi d.fresh)

theorem proj : Proj d.p := d.line.proj

theorem p_alt : d.p = P ν * (symmOn (unseen d.hi) * incl d.hi (strip d.lo α μ)) := by
  rw [p,pairProj,strip,filterBlock,mul_assoc,
    ← (sym_fixed d.hi _).eq,mul_assoc _ (incl d.hi (P μ)),← map_mul,
    (strip_line d.lo d.old).terminal]

theorem p_old : d.p * incl d.hi (strip d.lo α μ) = d.p := by
  rw [p,pairProj,mul_assoc,← map_mul,(strip_proj _ _ _).square]

theorem p_mid : d.p * incl d.hi (P μ) = d.p := by
  rw [p,pairProj,mul_assoc,← map_mul,(strip_line d.lo d.old).terminal']

theorem p_mid' : incl d.hi (P μ) * d.p = d.p := by
  simpa only [dag_mul,d.proj.self,dag_incl,dag_P] using congrArg dag d.p_mid

theorem p_fresh : d.p * symmOn (unseen d.hi) = d.p := by
  rw [p,pairProj,mul_assoc,← (sym_fixed d.hi _).eq,← mul_assoc,strip_sym]

theorem p_fresh' : symmOn (unseen d.hi) * d.p = d.p := by
  simpa only [dag_mul,d.proj.self,sym_dag] using congrArg dag d.p_fresh

theorem sym_fresh : SymmetricOn d.p (unseen d.hi) := by
  constructor
  · intro g hg
    conv_lhs => rw [← d.p_fresh',← mul_assoc,sym_left hg,d.p_fresh']
  intro g hg
  conv_lhs => rw [← d.p_fresh,mul_assoc,sym_right hg,d.p_fresh]

theorem sym_old : SymmetricOn d.p (segment d.lo d.hi) := by
  have he (g : SG n) (hg : Inside (segment d.lo d.hi) g) : d.p * U g = d.p := by
    obtain ⟨v,hv,rfl⟩ := inside_segment _ _ hg
    rw [p,pairProj,← incl_U,mul_assoc,← map_mul,(strip_symmetric _ _ _).right v hv]
  refine ⟨fun g hg => ?_,he⟩
  simpa only [dag_mul,d.proj.self,dag_U,inv_inv] using congrArg dag (he _ hg.inv)

theorem swap_compress :
    incl d.hi (P μ) * (blockSwap l n * d.p) = d.overlap • d.p := by
  let y := blockSwap l n * d.p
  have h1 : P ν * y = y := by
    rw [show y = _ from rfl,← mul_assoc,(P_comm _ _).eq,mul_assoc,d.line.terminal]
  have h2 : incl (d.lo.trans d.hi) (P α) * y = y := by
    dsimp only [y]
    rw [← mul_assoc,← (blockSwap_fixed _ _).eq,mul_assoc,d.line.initial']
  have h3 : symmOn (unseen d.hi)*y=y := by
    exact sym_fix_left fun _ hg => match_transport
      (matching_cross' _ _ d.size) d.sym_old hg
  have h4 : incl d.hi (symmOn (unseen d.lo))*y=y := by
    exact incl_sym_fix _ _ fun _ hg => match_transport (matching_cross _ _ d.size)
      d.sym_fresh (extend_inside _ _ hg)
  have he : d.p * y = incl d.hi (P μ) * y := by
    rw [d.p_alt,strip,filterBlock,map_mul,map_mul,incl_comp,mul_assoc,mul_assoc,
      mul_assoc,mul_assoc,h4,h2,← mul_assoc (symmOn _), (sym_fixed d.hi _).eq,mul_assoc,h3,
      ← mul_assoc,(P_comm _ _).eq,mul_assoc,h1]
  change incl d.hi (P μ) * y = _
  rw [← he,show y = blockSwap l n * d.p from rfl,← mul_assoc,
    d.line.sandwich (blockSwap_fixed _)]
  rfl

end Duo
end OrdinaryLieb.Exchange
