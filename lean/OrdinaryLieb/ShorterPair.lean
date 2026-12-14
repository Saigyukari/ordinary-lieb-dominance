module
public import OrdinaryLieb.PairMoments

/-! Removing the outside pair of labels. Endpoint selection lands on
the shorter pair of symmetric strips. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young YoungDiagram
open scoped Classical
variable {l m n : ℕ} {α : l.Partition} {μ : m.Partition} {ν : (n+1).Partition}
  {β : (l+1).Partition} {ξ : n.Partition}

theorem fixed_P (h : m ≤ n) (ξ : n.Partition) :
    Fixed (h.trans (Nat.le_succ n)) (nextAlg (P ξ)) := by
  intro x
  rw [← incl_comp (Nat.le_succ n) h]
  exact (P_comm _ _).map _

theorem incl_sym_fix' {x : A n} (h : m ≤ n) (s : Finset (Fin m))
    (hc : ∀ g, Inside s g → x*U (extend h g)=x) :
    x * incl h (symmOn s) = x := by
  have he : incl h (symmOn s)*dag x=dag x := by
    apply incl_sym_fix
    intro g hg
    simpa only [dag_mul,dag_U,map_inv,inv_inv] using congrArg dag (hc g⁻¹ hg.inv)
  simpa only [dag_mul,dag_dag,dag_incl,sym_dag] using congrArg dag he

theorem keep_factor {p q x : A n} (he : p*x=p) (hc : Commute q x) :
    p*q*x=p*q := by rw [mul_assoc,hc.eq,← mul_assoc,he]

theorem keep_product {p x y : A n} (hx : p*x=p) (hy : p*y=p) :
    p*(x*y)=p := by rw [← mul_assoc,hx,hy]

namespace Duo
variable (d : Duo α μ ν) (h : m ≤ n)

include d h in
theorem gap : l+1 ≤ m := by have := d.size;omega

theorem shorter (hb : β ∈ firsts α μ) (ht : ξ ∈ lasts μ ν) (h : m ≤ n)
    (d : Duo α μ ν) : Duo β μ ξ where
  lo := d.gap h
  hi := h
  size := by have := d.size;omega
  old := (d.old.shorten (first_iff.mp hb).1 (first_iff.mp hb).2).2
  fresh := (d.fresh.shorten (last_iff.mp ht).1 (last_iff.mp ht).2).1

theorem keep_old :
    d.p * incl d.hi (symmOn (unseen (d.gap h))) = d.p := by
  apply incl_sym_fix'
  intro g hg
  exact d.sym_old.right _ (extend_inside d.lo d.hi
    (hg.mono (unseen_mono _ _ (Nat.le_succ l))))

theorem keep_fresh :
    d.p * nextAlg (symmOn (unseen h)) = d.p := by
  apply incl_sym_fix'
  intro g hg
  apply d.sym_fresh.right
  apply (extend_inside h (Nat.le_succ n) hg).mono
  intro i hi
  exact (mem_unseen _ _).mpr ((mem_segment _ _ _).mp hi).1

theorem short_support (hb : β ∈ firsts α μ) (ht : ξ ∈ lasts μ ν) :
    d.p * (incl d.hi (incl (d.gap h) (P β)) * nextAlg (P ξ)) *
      nextAlg (d.shorter hb ht h).p =
    d.p * (incl d.hi (incl (d.gap h) (P β)) * nextAlg (P ξ)) := by
  let f := incl d.hi (incl (d.gap h) (P β))
  let g := nextAlg (P ξ)
  let x := d.p*(f*g)
  have hc : Fixed d.hi g := fixed_P h ξ
  have e1 : x*g=x := by
    rw [show x = d.p*(f*g) from rfl,mul_assoc,mul_assoc]
    change d.p*(f*(nextAlg (P ξ)*nextAlg (P ξ))) = _
    rw [← map_mul,P_sq]
  have e2 : x*incl d.hi (P μ) = x :=
    keep_factor d.p_mid (((P_comm μ _).symm.map (incl d.hi)).mul_left (hc _))
  have e3 : x*nextAlg (symmOn (unseen h))=x := by
    apply keep_factor (d.keep_fresh h)
    have ha : Commute f (nextAlg (symmOn (unseen h))) := by
      unfold f
      rw [← incl_comp (Nat.le_succ n) h]
      exact ((sym_fixed h _).symm.map _)
    exact ha.mul_left ((P_comm ξ _).map _)
  have e4 : x*f=x := by
    have hh : f*f=f := ((P_proj β).map (extend (d.gap h)) |>.map (extend d.hi)).square
    have hf : Commute g f := hc _
    rw [show x = d.p*(f*g) from rfl,mul_assoc,mul_assoc,hf.eq,← mul_assoc f,hh]
  have e5 : x*incl d.hi (symmOn (unseen (d.gap h)))=x :=
    keep_factor (d.keep_old h) (((sym_fixed (d.gap h) _).symm.map (incl d.hi)).mul_left (hc _))
  rw [(d.shorter hb ht h).p_alt]
  simp only [strip,filterBlock,map_mul,nextAlg,incl_comp]
  simpa only [x,f,g,nextAlg,incl_comp] using keep_product e1 (keep_product e3 (keep_product e2 (keep_product e4 e5)))

end Duo

theorem cond_support {p r e x : A n} (hp : Proj p) (hr : Proj r) (he : Proj e)
    (hf : p*r*e=p*r) (hc : Commute r x) {v : ℝ} (hv : e*x*e=v • e) :
    observeLine p (r*x) = v * observeLine p r := by
  have hh : e*(r*p)=r*p := by
    simpa only [dag_mul,hp.self,hr.self,he.self] using congrArg dag hf
  have ht : reg (p*r*x*(r*p)) = reg (p*(r*x)) := by
    rw [← mul_assoc _ r p,mul_assoc (p*r),← hc.eq,← mul_assoc (p*r),
      mul_assoc p r r,hr.square,mul_assoc p r x,reg_sandwich hp]
  have hu : p*r*x*(r*p) = p*r*(e*x*e)*(r*p) := by
    rw [mul_assoc (p*r) (e*x*e),mul_assoc (e*x),hh, mul_assoc e,
      ← mul_assoc (p*r) e,hf,mul_assoc]
  rw [observeLine_eq,← ht,hu,hv,mul_smul_comm,smul_mul_assoc,hf,← mul_assoc _ r p,
    mul_assoc p r r,hr.square,map_smul,reg_sandwich hp,smul_eq_mul,mul_div_assoc,observeLine_eq]

namespace Duo
variable (d : Duo α μ ν) (h : m ≤ n)

theorem peeled (hb : β ∈ firsts α μ) (ht : ξ ∈ lasts μ ν) :
    observeLine d.p (incl d.hi (incl (d.gap h) (P β)) * nextAlg (blockSwap (l+1) n) *
      nextAlg (P ξ)) =
    (d.shorter hb ht h).overlap * (lastMass h μ ν ξ * firstMass (d.gap h) α μ β) := by
  let f := incl d.hi (incl (d.gap h) (P β))
  have hf : Proj f := ((P_proj β).map (extend (d.gap h))).map (extend d.hi)
  have hg : Proj (nextAlg (P ξ)) := (P_proj ξ).map _
  have hc : Commute f (nextAlg (P ξ)) := (fixed_P h ξ _).symm
  have hx : Commute f (nextAlg (blockSwap (l+1) n)) := by
    unfold f
    rw [incl_comp,← incl_comp (Nat.le_succ n) ((d.gap h).trans h)]
    exact ((blockSwap_fixed _ _).symm.map _)
  have hy := (P_comm ξ (blockSwap (l+1) n)).map nextAlg
  have he := d.shorter hb ht h
  have hv : nextAlg he.p * nextAlg (blockSwap (l+1) n) * nextAlg he.p =
      he.overlap • nextAlg he.p := by
    rw [← map_mul,← map_mul,he.line.sandwich (blockSwap_fixed _),map_smul]
    rfl
  rw [mul_assoc,← hy.eq,← mul_assoc,
    cond_support d.proj (hf.mul hg hc) (he.proj.map _) (d.short_support h hb ht) (hx.mul_left hy) hv,
    d.pair_obs _ (fixed_P h ξ)]
  rfl

end Duo

end OrdinaryLieb.Exchange
