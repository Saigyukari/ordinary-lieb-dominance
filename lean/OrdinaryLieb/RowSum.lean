module
public import OrdinaryLieb.Directed

/-! Aggregate row inequalities while preserving both endpoint weights. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Gauss
open Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  {a : κ → ι → ℂ} {r : ℝ} {S : Finset κ} {x : κ → ℝ}

omit [Fintype κ] in
theorem weighted_rows (h : ∀ i ∈ S, ∑ j ∈ S, link a i j * rowTerm r (x i) (x j) ≤
    x i - correction r (x i)) {y : κ → ℝ} (hy : ∀ i, 0 ≤ y i) :
    (∑ i ∈ S, ∑ j ∈ S, link a i j *
      (y i*r*R r-(A r*y i+B r*y j)*x i)) ≤
      ∑ i ∈ S, y i*(x i - correction r (x i)) := by
  have hw := sum_le_sum (s:=S) fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hy i)
  apply le_trans _ hw
  have he : (∑ i ∈ S, ∑ j ∈ S, link a i j * B r*y j*x i) =
      ∑ i ∈ S, ∑ j ∈ S, link a i j * B r*y i*x j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [link_swap a j i]
  apply le_of_eq
  rw [← sub_eq_zero]
  have heq := congrArg (fun t => t - ∑ i ∈ S, ∑ j ∈ S, link a i j * B r*y i*x j) he
  simp only [sub_self] at heq
  rw [← neg_zero,← heq,neg_sub]
  simp only [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold rowTerm
  ring

theorem late_sum (ha : ∀ i, energy (a i) = 1) (hr : ρ ≤ r) (hu : r < 1)
    (hd : ∀ i ∈ S, ∑ j ∈ S, link a i j ≤ d) :
    r*(R r/(1+0.63*d)*(∑ i ∈ S, ∑ j ∈ S, link a i j)) ≤ ∑ i ∈ S, debt a S r i := by
  let x := debt a S r
  have h0 := rho_pos.trans_le hr
  have h := weighted_rows (S:=S) (x:=x) (r:=r) (a:=a)
    (fun _ hi => row_law ha h0 hu hi) (y:=fun _ => 1) (fun _ => zero_le_one)
  have hs : r*R r*(∑ i ∈ S, ∑ j ∈ S, link a i j) ≤ (1+0.63*d)*∑ i ∈ S, x i := by
    have he : r*R r*(∑ i ∈ S, ∑ j ∈ S, link a i j) =
        (∑ i ∈ S, ∑ j ∈ S, link a i j * (1*r*R r-(A r*1+B r*1)*x i)) +
        ∑ i ∈ S, (∑ j ∈ S, link a i j)*U r*x i := by
      simp only [mul_sum,sum_mul,← sum_add_distrib,U]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [he]
    apply le_trans (add_le_add_left h _)
    rw [← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro i hi
    have hx : 0 ≤ x i := (loss_range ha (scheduled S h0.le hu.le) (mem_univ i)).1
    have hh := mul_le_mul (hd i hi) (U_late hr hu.le) (U_nn h0.le hu.le) d_pos.le
    linarith only [mul_le_mul_of_nonneg_right hh hx,corr_nn h0.le hu.le hx]
  change _ ≤ ∑ i ∈ S, x i
  rw [← mul_assoc,← mul_div_assoc,div_mul_eq_mul_div]
  exact (div_le_iff₀ (by norm_num [d])).mpr (by linarith only [hs])

theorem early_sum (ha : ∀ i, energy (a i) = 1) (hr : 0 < r) (hu : r < 1)
    {c : κ → ℝ} (hc : ∀ i, c i ∈ Set.Icc (0:ℝ) ρ)
    {f : κ → κ → ℝ} (hf : ∀ i j, 0 ≤ f i j) (hd : ∀ i, ∑ j, f i j ≤ d)
    (hl : ∀ i j, link a i j = c i*c j*f i j) :
    r*(∑ i, ∑ j, f i j*edgePrice r (c i) (c j)) ≤ ∑ i, debt a univ r i := by
  let x := debt a univ r
  let y := fun i => Y r (c i)
  have h := weighted_rows (S:=univ) (x:=x) (r:=r) (a:=a)
    (fun _ hi => row_law ha hr hu hi) (y:=y) (fun i => (Y_pos hr.le hu.le (hc i).1).le)
  have he : (∑ i, x i) = ∑ i, y i*(x i-correction r (x i)) +
      ∑ i, spare r (c i) (x i) := by simp [spare,y,sum_sub_distrib]
  change _ ≤ ∑ i, x i
  rw [he]
  apply le_trans _ (add_le_add_left h _)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hx : 0 ≤ x i := (loss_range ha (scheduled univ hr.le hu.le) (mem_univ i)).1
  have hh := spare_nn hr.le hu.le (hc i).1 hx
  have hp : (∑ j, f i j*(spare r (c i) (x i)/d)) ≤ spare r (c i) (x i) := by
    rw [← sum_mul]
    exact (mul_le_mul_of_nonneg_right (hd i) (div_nonneg hh d_pos.le)).trans_eq
      (mul_div_cancel₀ _ d_pos.ne')
  apply le_trans _ (add_le_add_right hp _)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have ht := edge_estimate hr hu.le (hc i).1 (hc i).2 (hc j).1 (hc j).2 hx
  rw [hl]
  unfold y
  linarith only [mul_le_mul_of_nonneg_left ht (hf i j)]

end OrdinaryLieb.Gauss
