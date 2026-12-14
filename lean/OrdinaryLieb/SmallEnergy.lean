module
public import OrdinaryLieb.SiteBudget

/-! The 0.055 energy bound for arbitrary unit vectors and a translation
meeting the scaling conditions. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Gauss
open Real Finset
open Radial (offset trial coef price bonus Scaled adjusted J)

variable {ι κ η : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype η]
  {a : κ → ι → ℂ} {z t : κ → ℝ} {M : Matrix ι η ℂ}

theorem allocate (h : ∀ i, Scaled (z i) (t i)) (hc : capRows a t) :
    0.055*(∑ i, spent a t i) ≤
      (∑ i, adjusted (offset (z i)) (z i) (trial (z i)) (t i)) +
      (∑ i, ∑ j, interaction a t i j * J (coef (z i) (t i)) (coef (z j) (t j))) +
      (∑ i, ∑ j, interaction a t i j * bonus (z i) (z j)) := by
  let P i := price (z i) (t i)
  have hs : (∑ i, spent a t i * P i) ≤
      ∑ i, adjusted (offset (z i)) (z i) (trial (z i)) (t i) :=
    sum_le_sum fun i _ => (mul_le_mul_of_nonneg_right (hc i) (h i).price_nonneg).trans
      (h i).adjusted_price
  have he : (∑ i, ∑ j, interaction a t i j * ((P i+P j)/2)) = ∑ i, spent a t i * P i := by
    have hh := sum_symmetric (inter_swap a t) (fun i _ => P i)
    simp only [spent,mul_div_assoc',mul_add,sum_add_distrib,← sum_div,sum_mul]
    linarith only [hh]
  apply le_trans _ (add_le_add_left (add_le_add_left (he.le.trans hs) _) _)
  simp only [spent,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  unfold P
  linarith only [mul_le_mul_of_nonneg_left ((h i).pair (h j)) (inter_nn h a i j)]

theorem gaussian_lower (ha : ∀ i, energy (a i) = 1)
    (h : ∀ i, Scaled (noise a M i) (t i)) (hc : capRows a t)
    (hb : cost M = ∑ i, t i*noise a M i/(26/5)) :
    0.055*(∑ i, spent a t i) ≤ log (avg a 1 univ) + ∑ i, log (t i) := by
  let z := noise a M
  let x i := trial (z i)
  let y i := offset (z i)
  have he := trial_early ha h hc
  have hl := trial_late ha h hc
  have ht := log_trial (B:=M) (x:=x) (y:=y) ha (fun i => Radial.valid (h i).nonneg)
  have hw : (∑ i, adjusted (y i) (z i) (x i) (t i)) =
      (∑ i, (log ((1+x i)/(1+y i)) + Δ (y i) (z i) (x i))) - cost M + ∑ i, log (t i) := by
    rw [hb,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold adjusted Δ z
    ring
  have hu := allocate h hc
  unfold x y z at *
  linarith only [hu,hw,ht,he,hl]

end OrdinaryLieb.Gauss
