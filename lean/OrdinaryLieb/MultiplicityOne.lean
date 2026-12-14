module
public import OrdinaryLieb.StripCorner

/-! Multiplicity one is used as a coefficient identity, without constructing
a seminormal tableau basis. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
open scoped Classical
variable {m n : ℕ} {p : A n} {h : m ≤ n}

theorem factor_average (ν : n.Partition) {x : A n} (h1 : P ν*x=x) (y : A n) :
    (∑ g : SG n, reg (x*U g*y*U g⁻¹)) = (Fintype.card (SG n):ℝ)*reg x*tr ν y := by
  have he (g : SG n) : reg (x*U g*y*U g⁻¹) = pl ν * tr ν (x*(U g*y*U g⁻¹)) := by
    rw [← reg_P_mul,← mul_assoc,h1]
    simp only [mul_assoc]
  simp_rw [he,← mul_sum,tr_orbit]
  have hh : reg x = pl ν * tr ν x := by rw [← reg_P_mul,h1]
  rw [hh]
  ring

theorem unit_trace (μ : m.Partition) :
    (∑ k : SG m, tr μ (U k)^2) * pl μ = 1 := by
  have he := tr_P μ μ
  rw [ite_eq_left rfl,P,map_sum] at he
  rw [← he,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [map_smul,smul_eq_mul,tr_U]
  ring

theorem corner_trace {μ : m.Partition} {ν : n.Partition}
    (hf : Fixed h p) (hi : p * incl h (P μ) = p) (hv : P ν * p = p) :
    (∑ g, atG g (corner h p g)) * pl ν * pl μ =
      (Fintype.card (SG n):ℝ)*reg p^2 := by
  have he (k : SG m) : reg (p * incl h (U k)) = reg p*tr μ (U k) := by
    simpa only [hi] using compress_inside h μ (U k) p hf
  have hh (k : SG m) : P ν*(incl h (U k)*p) = incl h (U k)*p := by
    rw [← mul_assoc,(P_comm ν _).eq,mul_assoc,hv]
  have ht (k : SG m) :
      (∑ g, atG g (incl h (U k)*p*U g*p*incl h (U k⁻¹))) * pl ν =
      (Fintype.card (SG n):ℝ)*reg p^2 * tr μ (U k)^2 := by
    have hx := factor_average ν (hh k) (p*incl h (U k⁻¹))
    have hy : reg (p*incl h (U k⁻¹)) = pl ν * tr ν (p*incl h (U k⁻¹)) := by
      rw [← reg_P_mul,← mul_assoc,hv]
    conv_lhs =>
      lhs
      arg 2
      ext g
      rw [← reg_right]
    simp only [← mul_assoc] at hx
    rw [hx,reg_comm,he,mul_assoc _ (tr ν _) (pl ν),mul_comm _ (pl ν),← hy,he]
    rw [tr_U,tr_U,psi_inv]
    ring
  unfold corner
  simp only [map_sum]
  rw [sum_comm,sum_mul]
  simp_rw [ht]
  rw [← mul_sum,mul_assoc,unit_trace,mul_one]

def fraction (μ : m.Partition) (ν : n.Partition) := (degree μ:ℝ)/degree ν

theorem fraction_pos (μ : m.Partition) (ν : n.Partition) : 0 < fraction μ ν :=
  div_pos (pos μ) (pos ν)

structure Line (h : m ≤ n) (μ : m.Partition) (ν : n.Partition) (p : A n) : Prop where
  proj : Proj p
  fixed : Fixed h p
  initial : p * incl h (P μ) = p
  terminal : P ν * p = p
  size : reg p = pl ν * fraction μ ν

namespace Line
variable {μ : m.Partition} {ν : n.Partition} (l : Line h μ ν p)
include l

theorem pos_reg : 0 < reg p := l.size.symm ▸ mul_pos (pl_pos ν) (fraction_pos μ ν)

theorem trace : ∑ g, atG g (corner h p g) = (Fintype.card (SG m):ℝ) := by
  apply mul_right_cancel₀ (pl_pos μ).ne'
  apply mul_right_cancel₀ (pl_pos ν).ne'
  rw [mul_assoc,mul_comm (pl μ),← mul_assoc,corner_trace l.fixed l.initial l.terminal,
    Fintype.card_perm,Fintype.card_fin,Fintype.card_perm,Fintype.card_fin,l.size,pl,pl,fraction]
  have := pos μ
  have := pos ν
  field_simp

theorem compress {y : A n} (hy : Fixed h y) (hl : p*y=y) (hr : y*p=y) :
    y = (reg y/reg p) • p := corner_scalar l.proj l.fixed l.pos_reg l.trace hy hl hr

theorem sandwich {x : A n} (hx : Fixed h x) :
    p*x*p = (reg (p*x)/reg p) • p := by
  rw [← reg_sandwich l.proj x]
  apply l.compress
  · exact fun z => ((l.fixed z).mul_left (hx z)).mul_left (l.fixed z)
  · rw [← mul_assoc,← mul_assoc,l.proj.square]
  rw [mul_assoc _ p p,l.proj.square]

end Line
end OrdinaryLieb.Exchange
