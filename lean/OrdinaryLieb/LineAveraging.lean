module
public import OrdinaryLieb.LineWeights

/-! Averaging a full-width line over the middle subgroup. The answer
on a smaller line is a normalized content product. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young YoungDiagram
open scoped Classical
variable {l m n : ℕ} {α : l.Partition} {μ : m.Partition} {ν : n.Partition}
  {h : m ≤ n} {p x : A n}

def orbitSum (h : m ≤ n) (x : A n) :=
  ∑ g : SG m, incl h (U g)*x*incl h (U g⁻¹)

theorem orbit_fixed (h : m ≤ n) (x : A n) : Fixed h (orbitSum h x) := by
  apply fixed_of_group
  intro a
  change orbitSum h x * incl h (U a) = incl h (U a)*orbitSum h x
  rw [orbitSum,sum_mul,mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ ?_
  intro g
  change _ = incl h (U (a*g))*x*incl h (U (a*g)⁻¹)*incl h (U a)
  rw [map_mul U a,map_mul (incl h),mul_assoc _ (incl _ (U _⁻¹)),← map_mul (incl h) (U (a*g)⁻¹),
    ← map_mul U (a*g)⁻¹,mul_inv_rev,mul_assoc g⁻¹,inv_mul_cancel,mul_one]
  simp only [mul_assoc]

theorem reg_orbit (hx : Fixed h p) (x : A n) :
    reg (p * orbitSum h x) = (m.factorial:ℝ) * reg (p*x) := by
  have he (g : SG m) :
      reg (p*(incl h (U g)*x*incl h (U g⁻¹))) = reg (p*x) := by
    rw [← mul_assoc,← mul_assoc,(hx _).eq,mul_assoc (incl h (U g)),incl_U,incl_U,
      map_inv (extend _),reg_conj]
  rw [orbitSum,mul_sum,map_sum]
  simp only [he,sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin]

theorem Line.orbit {p : A n} (u : Line h μ ν p) (x : A n) :
    p*orbitSum h x*p = ((m.factorial:ℝ)*(reg (p*x)/reg p)) • p := by
  rw [u.sandwich (orbit_fixed _ _),reg_orbit u.fixed,mul_div_assoc]

theorem strip_cross_zero (k : l ≤ m) (h : m ≤ n) (a : Horizontal α ν)
    (hn : ¬ Horizontal α μ) :
    strip h μ ν * strip (k.trans h) α ν = 0 := by
  have he : ¬ (ofPartition α ≤ ofPartition μ ∧ ofPartition μ ≤ ofPartition ν) := by
    rintro ⟨hl,hr⟩
    exact hn (a.shorten hl hr).1
  have hh := (strip_line (k.trans h) a).sub_zero k h μ he
  rw [strip_middle h a k]
  simpa only [dag_mul,(strip_proj _ _ _).self,dag_incl,dag_P,map_zero] using congrArg dag hh

def portion (α : l.Partition) (μ : m.Partition) (p : ℕ) :=
  if Horizontal α μ then normEigen α μ p / (m.choose (m-l):ℝ) else 0

theorem strip_average (k : l ≤ m) (h : m ≤ n) (a : Horizontal α ν)
    (hw : width ν ≤ n-l) (μ : m.Partition) :
    strip h μ ν * orbitSum h (strip (k.trans h) α ν) * strip h μ ν =
    ((m.factorial:ℝ) * portion α μ (n-l)) • strip h μ ν := by
  by_cases b : Horizontal μ ν
  · rw [(strip_line h b).orbit,portion]
    by_cases c : Horizontal α μ
    · rw [line_weight k h a hw b c,ite_eq_left c]
    rw [strip_cross_zero k h a c,map_zero,zero_div,ite_eq_right c]
  rw [strip_zero h b,zero_mul,zero_mul,smul_zero]

end OrdinaryLieb.Exchange
