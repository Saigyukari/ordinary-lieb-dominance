module
public import OrdinaryLieb.SwapPositive

/-! Centered sign-twisted comparison for a fixed pair of initial shapes.
The factor common to all terminal diagrams cancels. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young Matrix
open scoped Classical ComplexOrder
variable {l m n : ℕ} {α : l.Partition} {μ : m.Partition} {ν : n.Partition}
  {H : Matrix (Fin n) (Fin n) ℂ}

theorem prefilter_proj (h : m ≤ n) {x : A m} (hx : Proj x) : Proj (prefilter h x) :=
  (hx.map _).mul (sym_proj _) (sym_fixed h _).symm

theorem matching_reg (k : l ≤ m) (h : m ≤ n) (e : l+n=m+m) (ht : m<n)
    {x : A m} (hx : Proj x) : reg (matchingTest l h x) = 0 := by
  have hp := prefilter_proj h hx
  rw [matchingTest,map_smul,hp.self,reg_sandwich hp,prefilter_sum,sum_mul,map_sum]
  refine smul_eq_zero_of_right _ (sum_eq_zero ?_)
  intro a _
  rw [sum_mul,map_sum]
  refine sum_eq_zero fun g hg => ?_
  have hh : extend h a*g*matching l n ≠ 1 := by
    intro hh
    have he := eq_inv_of_mul_eq_one_left hh
    rw [matching_inv] at he
    let i := marked ht
    have hi : i ∈ unseen h := (mem_unseen _ _).mpr le_rfl
    have hg' := (mem_groupOn.mp hg).stay hi
    have hn : (extend h a*g) i ∈ unseen h := by
      rw [Perm.mul_apply,extend_out _ _ ((mem_unseen _ _).mp hg')]
      exact hg'
    rw [he,matching_cross' k h e,mem_segment] at hn
    exact hn.2.false
  rw [smul_mul_assoc,map_smul,blockSwap,← map_mul,reg_U,ite_eq_right hh,smul_zero]

theorem prefilter_pair (k : l ≤ m) (h : m ≤ n) (α : l.Partition)
    (μ : m.Partition) (ν : n.Partition) :
    P ν * prefilter h (strip k α μ) = pairProj k h α μ ν := by
  have he : P μ * strip k α μ = strip k α μ := by rw [strip,← mul_assoc,P_sq]
  change P ν * (incl h (strip k α μ) * symmOn (unseen h)) =
    P ν * (incl h (P μ)*symmOn (unseen h)) * incl h (strip k α μ)
  rw [mul_assoc,
    ← (sym_fixed h (P μ)).eq,mul_assoc,← map_mul,he,(sym_fixed h _).eq]

theorem matching_trace (k : l ≤ m) (h : m ≤ n) (e : l+n=m+m) (a : Horizontal α μ)
    (ν : n.Partition) :
    pl ν * tr ν (matchingTest l h (strip k α μ)) =
    (degree α:ℝ)/n.factorial * (if Horizontal μ ν then
      (-1:ℝ)^(n-m) * degree ν * Elim.Z (cs μ ν) (cs α μ) else 0) := by
  let y := prefilter h (strip k α μ)
  have hp := prefilter_proj h (strip_proj k α μ)
  have ht : pl ν * tr ν (matchingTest l h (strip k α μ)) =
      (-1:ℝ)^(n-m) * reg (pairProj k h α μ ν * blockSwap l n) := by
    rw [← reg_P_mul,matchingTest,hp.self,sgn_matching h e,mul_smul_comm,map_smul,smul_eq_mul,
      ← mul_assoc,reg_comm,← mul_assoc,← mul_assoc,← (P_comm _ _).eq,mul_assoc (P ν) y y,
      hp.square,prefilter_pair]
  rw [ht]
  split
  · rename_i hv
    have d : Duo α μ ν := ⟨k,h,e,a,hv⟩
    have he : reg (d.p*blockSwap l n) = Elim.Z (cs μ ν) (cs α μ) * (pl ν * fraction α ν) := by
      rw [← matched_swap d,← d.line.size,Duo.overlap,observeLine_eq,div_mul_cancel₀ _ d.line.pos_reg.ne']
    change (-1:ℝ)^(n-m) * reg (d.p * blockSwap l n) = _
    rw [he,pl,fraction]
    field_simp [(pos ν).ne']
  · rename_i hn
    rw [pairProj,strip_zero _ hn,zero_mul,zero_mul,map_zero,mul_zero,mul_zero]

theorem last_row_test (k : l ≤ m) (h : m ≤ n) (e : l+n=m+m) (ht : m<n)
    (a : Horizontal α μ) (ha : H.PosSemidef) :
    0 ≤ ∑ ν : n.Partition, if Horizontal μ ν then
      (-1:ℝ)^(n-m) * degree ν * Elim.Z (cs μ ν) (cs α μ) * excess H ν.conjugate else 0 := by
  have hh := central_test ha (matched_nonneg k h e (strip k α μ))
    (matching_reg k h e ht (strip_proj _ _ _))
  apply nonneg_of_mul_nonneg_right _ (show 0 < (degree α:ℝ)/n.factorial from div_pos (pos α) (by positivity))
  rw [mul_sum]
  convert hh using 1
  exact sum_congr rfl fun ν _ => by rw [matching_trace k h e a];simp [shape,ite_mul,mul_ite,mul_assoc]

end OrdinaryLieb.Exchange
