module
public import OrdinaryLieb.UnitRow

/-! Explicit endpoint evaluations, with the top coefficient read at a nonnegative integer. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d : ℕ} {x t : ℝ} {μ : m.Partition} {S : Finset ℕ}


theorem normalized_base (hq : q ≤ b) (hx : 0 ≤ x) (r : ℕ → ℝ) :
    baseline b x (normalizedPoly b q r) =
      weight b x q * ∏ i ∈ tailCols b q, (1+(b+x+1)*r i) := by
  rw [baseline,evalAt_apply,normalizedPoly,mul_div_right_comm,falling_nat hq,fall_weight hq hx]

theorem normalized_top (hq : q ≤ b) (r : ℕ → ℝ) :
    read b q (normalizedPoly b q r) =
      ∏ i ∈ tailCols b q, (1+((b:ℝ)-q+1)*r i) := by
  have hz (i : ℕ) (hi : i < b-q) : normalizedPoly b q r i = 0 := by
    rw [normalizedPoly,fall_small hi,mul_zero,zero_mul]
  rw [read,LinearMap.smul_apply,smul_eq_mul,atZero_top hz,normalizedPoly,
    falling_nat hq,falling_nat le_rfl,Nat.descFactorial_self,mul_comm (b.descFactorial q:ℝ),
    ← Nat.cast_mul,Nat.factorial_mul_descFactorial hq,inv_mul_cancel_left₀ (by positivity),
    Nat.cast_sub hq]

def ratio (b : ℕ) (x : ℝ) (i : ℕ) :=
  (x+3*b-1-i)/((2:ℝ)*b-2-i)*(((b:ℝ)-i)/(x+1+i))

def R (b : ℕ) (x : ℝ) (q : ℕ) := ∏ i ∈ range q, ratio b x i
def V (b q : ℕ) := ∏ i ∈ range q, (((3:ℝ)*b-q-1-i)/(2*b-2-i))

theorem nat2 (hb : 2 ≤ b) : (2:ℝ) ≤ b := by exact_mod_cast hb

theorem denom_pos (hb : 2 ≤ b) (hi : i < b) : 0 < (2:ℝ)*b-2-i := by
  have he : (i:ℝ)+1 ≤ b := by exact_mod_cast hi
  linarith [nat2 hb]

theorem ratio_pos (hb : 2 ≤ b) (hx : 0 ≤ x) (hi : i < b) : 0 < ratio b x i := by
  have h := denom_pos hb hi
  have hu : (i:ℝ) < b := by exact_mod_cast hi
  exact mul_pos (div_pos (by linarith [nat2 hb]) h) (div_pos (by linarith) (by positivity))

theorem R_pos (hb : 2 ≤ b) (hx : 0 ≤ x) (hq : q ≤ b) : 0 < R b x q :=
  prod_pos fun _ hi => ratio_pos hb hx ((mem_range.mp hi).trans_le hq)
theorem V_pos (hb : 2 ≤ b) (hq : q ≤ b) : 0 < V b q := by
  refine prod_pos fun i hi => ?_
  have h := denom_pos hb ((mem_range.mp hi).trans_le hq)
  have hu : (q:ℝ) ≤ b := by exact_mod_cast hq
  exact div_pos (by linarith) h

def maxRecip (b i : ℕ) := (edge b i)⁻¹

theorem prod_tail (hq : q ≤ b) (f : ℕ → ℝ) :
    ∏ i ∈ tailCols b q, f i = ∏ i ∈ range q, f (b-1-i) := by
  rw [tailCols,prod_Ico_eq_prod_range,Nat.sub_sub_self hq,← prod_range_reflect _ q]
  exact prod_congr rfl fun i hi => by rw [show b-q+(q-1-i)=b-1-i by have := mem_range.mp hi;omega]

theorem top_prod (hb : 2 ≤ b) (hq : q ≤ b) (a : ℝ) :
    (∏ i ∈ tailCols b q, (1+a*maxRecip b i)) =
      ∏ i ∈ range q, ((2*b-2-i+a)/(2*b-2-i)) := by
  rw [prod_tail hq]
  refine prod_congr rfl fun i hi => ?_
  have ht := (mem_range.mp hi).trans_le hq
  have he : edge b (b-1-i) = 2*b-2-i := by
    rw [edge,Nat.cast_sub (by omega),Nat.cast_sub (by omega)];push_cast;ring
  rw [maxRecip,he,← div_eq_mul_inv,one_add_div (denom_pos hb ht).ne']


theorem R_eq (hb : 2 ≤ b) (hq : q ≤ b) :
    R b x q = weight b x q * ∏ i ∈ tailCols b q, (1+(b+x+1)*maxRecip b i) := by
  rw [top_prod hb hq,weight,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by rw [ratio,mul_comm,show x+3*b-1-i = 2*b-2-i+(b+x+1) by ring]

theorem V_eq (hb : 2 ≤ b) (hq : q ≤ b) :
    V b q = ∏ i ∈ tailCols b q, (1+((b:ℝ)-q+1)*maxRecip b i) := by
  rw [top_prod hb hq]
  exact prod_congr rfl fun i _ => by rw [show (3:ℝ)*b-q-1-i = 2*b-2-i+((b:ℝ)-q+1) by ring]

theorem maxRecip_pos (hb : 2 ≤ b) (i : ℕ) : 0 < maxRecip b i := by
  apply inv_pos.mpr
  unfold edge
  linarith [nat2 hb,Nat.cast_nonneg (α:=ℝ) i]

theorem Bounds.invEdge_lo (a : Bounds b x μ) (h : Valid b μ S) (hi : i ∈ tailCols b S.card) :
    maxRecip b i ≤ invEdge b μ S i := by
  refine le_trans ?_ (a.invEdge_ge h hi)
  rw [maxRecip,← one_div,← one_div]
  exact one_div_le_one_div_of_le (by linarith [a.profile i,a.edge_pos i])
    (sub_le_self _ (by positivity))

theorem Bounds.norm_lower (a : Bounds b x μ) (h : Valid b μ S) (ht : 0 ≤ t) :
    (∏ i ∈ tailCols b S.card, (1+t*maxRecip b i)) ≤
      ∏ i ∈ tailCols b S.card, (1+t*invEdge b μ S i) :=
  prod_le_prod₀ (fun _ _ => add_nonneg zero_le_one
    (mul_nonneg ht (maxRecip_pos a.size _).le))
    fun _ hi => add_le_add_right (mul_le_mul_of_nonneg_left (a.invEdge_lo h hi) ht) _

theorem Bounds.R_le (a : Bounds b x μ) (h : Valid b μ S) :
    R b x S.card ≤ baseline b x (unitRow b μ S) := by
  rw [a.normalized h,normalized_base h.2 a.nonneg,R_eq a.size h.2]
  exact mul_le_mul_of_nonneg_left (a.norm_lower h (by linarith [a.nonneg,Nat.cast_nonneg (α:=ℝ) b]))
    (weight_pos h.2 a.nonneg).le

theorem Bounds.V_le (a : Bounds b x μ) (h : Valid b μ S) :
    V b S.card ≤ read b S.card (unitRow b μ S) := by
  rw [a.normalized h,normalized_top h.2,V_eq a.size h.2]
  exact a.norm_lower h (by linarith [show (S.card:ℝ) ≤ b by exact_mod_cast h.2])

end OrdinaryLieb.Spectral
