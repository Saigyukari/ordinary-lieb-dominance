module
public import OrdinaryLieb.StripPair

/-! Exact endpoint independence and the expectation identities used
in the three pieces of the marked exchange field. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young YoungDiagram
open scoped Classical
variable {l m n : ℕ} {α : l.Partition} {μ : m.Partition} {ν : n.Partition}

theorem observeLine_insert {p : A n} (hp : Proj p) (x : A n) :
    observeLine p (x*p) = observeLine p x := by
  rw [observeLine_eq,observeLine_eq,← mul_assoc,reg_sandwich hp]

theorem observeLine_absorb {p : A n} {x y : A n} {c : ℝ} (he : x*p = c • p) :
    observeLine p (y*x) = c * observeLine p y := by
  rw [observeLine_eq,observeLine_eq,reg_comm p,mul_assoc y,he,mul_smul_comm,
    map_smul,smul_eq_mul,mul_div_assoc,reg_comm y]

theorem Line.block {p : A m} {q : A n} {k : l ≤ m} {h : m ≤ n}
    (u : Line k α μ p) (v : Line h μ ν q) (x : A m) :
    observeLine (q*incl h p) (incl h x) = observeLine p x := by
  rw [observeLine_eq,observeLine_eq,mul_assoc,← map_mul,v.contract,v.contract,mul_div_mul_left _ _ v.pos_reg.ne',
    ← mul_div_mul_left _ _ (pl_pos μ).ne',← reg_P_mul,← reg_P_mul,← mul_assoc,
    u.terminal]

namespace Duo
variable (d : Duo α μ ν)

theorem old_obs (x : A m) :
    observeLine d.p (incl d.hi x) = observeLine (strip d.lo α μ) x :=
  (strip_line _ d.old).block (strip_line _ d.fresh) _

theorem fresh_compress {y : A n} (hy : Fixed d.hi y) :
    (symmOn (unseen d.hi)*y)*d.p = observeLine (strip d.hi μ ν) y • d.p := by
  let q := strip d.hi μ ν
  have he : (symmOn (unseen d.hi) * y)*q = q*y*q := by
    conv_rhs =>
      lhs;lhs;rw [show q = P ν * (incl d.hi (P μ)*symmOn (unseen d.hi)) from rfl]
    have hh := strip_line d.hi d.fresh
    have hc := ((P_comm ν (symmOn (unseen d.hi)*y)).mul_left
      ((sym_fixed d.hi (P μ)).mul_left (hy (P μ))).symm).eq
    rw [← mul_assoc (P ν),mul_assoc (P ν * _),hc,mul_assoc (symmOn _ * _),
      mul_assoc (P ν),hh.initial',hh.terminal]
  rw [p,pairProj,← mul_assoc,he,(strip_line _ d.fresh).sandwich hy,smul_mul_assoc]
  rfl

theorem pair_obs (x : A m) {y : A n} (hy : Fixed d.hi y) :
    observeLine d.p (incl d.hi x * y) =
    observeLine (strip d.hi μ ν) y * observeLine (strip d.lo α μ) x := by
  rw [← d.old_obs,← observeLine_absorb (d.fresh_compress hy)]
  rw [observeLine_eq,observeLine_eq,← mul_assoc (incl _ _),(sym_fixed d.hi x).symm.eq,
    mul_assoc (symmOn _),← mul_assoc _ (symmOn _),d.p_fresh]

theorem swap_old (x : A m) :
    observeLine d.p (incl d.hi x * blockSwap l n) =
    d.overlap * observeLine (strip d.lo α μ) x := by
  rw [← d.old_obs,← observeLine_absorb
    (show (incl d.hi (P μ)*blockSwap l n)*d.p = d.overlap • d.p by rw [mul_assoc,d.swap_compress])]
  rw [observeLine_eq,observeLine_eq,← mul_assoc (incl _ _),← map_mul,
    ← (P_comm μ _).eq,map_mul (incl d.hi),mul_assoc (incl _ (P μ)),← mul_assoc _ (incl _ (P μ)),d.p_mid]

theorem swap_fresh {y : A n} (hy : Fixed d.hi y) :
    observeLine d.p (blockSwap l n * y) =
    observeLine (strip d.hi μ ν) y * d.overlap := by
  have he : observeLine d.p (blockSwap l n*y) = d.overlap * observeLine d.p y := by
    have hh : (incl d.hi (P μ))*(y*d.p) = y*d.p := by
      rw [← mul_assoc,← (hy _).eq,mul_assoc,d.p_mid']
    have ht := congrArg dag d.swap_compress
    simp only [dag_mul,d.proj.self,dag_incl,dag_P,blockSwap_self,map_smul] at ht
    rw [← observeLine_insert d.proj (blockSwap _ _ * _),mul_assoc,← hh,
      observeLine_eq,← mul_assoc,← mul_assoc,ht,smul_mul_assoc,map_smul,smul_eq_mul,
      ← mul_assoc,reg_sandwich d.proj,mul_div_assoc,observeLine_eq]
  rw [he,mul_comm]
  have hh := d.pair_obs 1 hy
  rw [map_one,one_mul,observeLine_one (strip_line _ d.old).pos_reg,mul_one] at hh
  rw [hh]

theorem swap_pair (x : A m) {y : A n} (hy : Fixed d.hi y) :
    observeLine d.p (incl d.hi x * blockSwap l n * (symmOn (unseen d.hi)*y)) =
    observeLine (strip d.hi μ ν) y * (d.overlap * observeLine (strip d.lo α μ) x) := by
  rw [observeLine_absorb (d.fresh_compress hy),d.swap_old]

end Duo
end OrdinaryLieb.Exchange
