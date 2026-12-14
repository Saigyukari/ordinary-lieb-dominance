module
public import OrdinaryLieb.RowTangent

/-! Integrated estimates for a partial dilution and an all-site dilution. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Gauss
open Real Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  {a : κ → ι → ℂ} {S : Finset κ}

theorem curve_cont (ha : ∀ i, energy (a i) = 1) (S : Finset κ) :
    ContinuousOn (curve a S) (Set.Icc 0 1) := by
  intro r hr
  obtain ⟨_,hd,-⟩ := curve_deriv a ha S hr.1 hr.2
  exact hd.continuousAt.continuousWithinAt

theorem late_price (ha : ∀ i, energy (a i) = 1)
    (hd : ∀ i ∈ S, ∑ j ∈ S, link a i j ≤ d) :
    0.0065*(∑ i ∈ S, ∑ j ∈ S, link a i j) ≤
      log (avg a 1 univ)-log (avg a (schedule S ρ) univ) := by
  let W := ∑ i ∈ S, ∑ j ∈ S, link a i j
  let F := fun t => mass t/(1+0.63*d)*W
  have hw : 0 ≤ W := sum_nonneg fun i _ => sum_nonneg fun j _ => link_nn _ i j
  have ht : ρ ≤ 1 := by norm_num [ρ]
  have he := fun {r : ℝ} (hr : 0 ≤ r) =>
    ((mass_deriv hr).div_const (1+0.63*d)).mul_const W
  rw [← curve_one a S]
  change 0.0065*W ≤ curve a S 1-curve a S ρ
  apply le_trans _ (Tilt.compare_increments (f:=F) (g:=curve a S) ht
    (fun r hr => (he (rho_pos.le.trans hr.1)).continuousAt.continuousWithinAt)
    ((curve_cont ha S).mono (Set.Icc_subset_Icc_left rho_pos.le)) ?_)
  · unfold F
    rw [← sub_mul,← sub_div,mass_late]
    exact mul_le_mul_of_nonneg_right (by norm_num [d]) hw
  intro r hr
  have h0 := rho_pos.trans hr.1
  obtain ⟨v,hv,hh⟩ := curve_deriv a ha S h0.le hr.2.le
  refine ⟨_,_,he h0.le,hv,le_of_mul_le_mul_left ?_ h0⟩
  rw [hh]
  exact late_sum ha hr.1.le hr.2 hd

omit [Fintype ι] [DecidableEq κ] in
theorem sum_symmetric {f : κ → κ → ℝ} (hf : ∀ i j, f i j = f j i)
    (g : κ → κ → ℝ) : (∑ i, ∑ j, f i j*g j i) = ∑ i, ∑ j, f i j*g i j := by
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hf j i]

omit [Fintype ι] [DecidableEq κ] in
theorem credit_sum {c : κ → ℝ} (hc : ∀ i, c i ∈ Set.Icc (0:ℝ) ρ)
    {f : κ → κ → ℝ} (hf : ∀ i j, 0 ≤ f i j) (hs : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j*Radial.J (c i) (c j)) ≤
      (∑ i, ∑ j, f i j*credit (c i) (c j) 1) - ∑ i, ∑ j, f i j*credit (c i) (c j) 0 := by
  let g i j := credit (c i) (c j) 1-credit (c i) (c j) 0
  have he : (∑ i, ∑ j, f i j*Radial.J (c i) (c j))*2 ≤
      (∑ i, ∑ j, f i j*g i j)+(∑ i, ∑ j, f i j*g j i) := by
    simp only [sum_mul,← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    unfold g
    linarith only [mul_le_mul_of_nonneg_left
      (pair_credit (hc i).1 (hc i).2 (hc j).1 (hc j).2) (hf i j)]
  rw [sum_symmetric hs g] at he
  simp only [g,mul_sub,sum_sub_distrib] at he
  linarith only [he]

theorem early_price (ha : ∀ i, energy (a i) = 1)
    {c : κ → ℝ} (hc : ∀ i, c i ∈ Set.Icc (0:ℝ) ρ)
    {f : κ → κ → ℝ} (hf : ∀ i j, 0 ≤ f i j) (hs : ∀ i j, f i j = f j i)
    (hd : ∀ i, ∑ j, f i j ≤ d) (hl : ∀ i j, link a i j = c i*c j*f i j) :
    (∑ i, ∑ j, f i j*Radial.J (c i) (c j)) ≤ log (avg a 1 univ) := by
  let F := fun r => ∑ i, ∑ j, f i j*credit (c i) (c j) r
  have he {r : ℝ} (hr : 0 ≤ r) : HasDerivAt F (∑ i, ∑ j, f i j*slope (c i) (c j) r) r :=
    HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum
      fun j _ => (credit_deriv (c i) (c j) hr).const_mul (f i j))
  have h : F 1 - F 0 ≤ curve a univ 1 - curve a univ 0 := by
    apply Tilt.compare_increments zero_le_one
      (fun r hr => (he hr.1).continuousAt.continuousWithinAt) (curve_cont ha univ)
    intro r hr
    obtain ⟨v,hv,hh⟩ := curve_deriv a ha univ hr.1.le hr.2.le
    refine ⟨_,_,he hr.1.le,hv,le_of_mul_le_mul_left ?_ hr.1⟩
    rw [hh]
    apply le_trans _ (early_sum ha hr.1 hr.2 hc hf hd hl)
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (slope_le hr.1.le hr.2.le (hc i).1 (hc i).2
        (hc j).1 (hc j).2) (hf i j)) hr.1.le
  rw [curve_one,curve_zero,sub_zero] at h
  exact (credit_sum hc hf hs).trans h

end OrdinaryLieb.Gauss
