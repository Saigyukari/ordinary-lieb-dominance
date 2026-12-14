module
public import OrdinaryLieb.RetentionPrice

/-! The allocation of a site budget over the directed off-diagonal entries. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Gauss
open Real Finset
open Radial (offset trial coef price bonus Scaled adjusted J)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  {a : κ → ι → ℂ} {z t q : κ → ℝ}

def interaction (a : κ → ι → ℂ) (t : κ → ℝ) (i j : κ) :=
  t i*t j*link a i j
def spent (a : κ → ι → ℂ) (t : κ → ℝ) (i : κ) := ∑ j, interaction a t i j
def capRows (a : κ → ι → ℂ) (t : κ → ℝ) :=
  ∀ i, spent a t i ≤ t i*(26/5-t i)

omit [Fintype κ] in
theorem inter_swap (a : κ → ι → ℂ) (t : κ → ℝ) (i j : κ) :
    interaction a t i j = interaction a t j i := by
  rw [interaction,interaction,link_swap,mul_comm (t i)]

omit [Fintype κ] in
theorem inter_nn (h : ∀ i, Scaled (z i) (t i)) (a : κ → ι → ℂ) (i j : κ) :
    0 ≤ interaction a t i j :=
  mul_nonneg (mul_nonneg (h i).pos.le (h j).pos.le) (link_nn _ _ _)

theorem spent_max (h : ∀ i, Scaled (z i) (t i)) (hc : capRows a t) (i : κ) :
    spent a t i ≤ d := by
  apply (hc i).trans
  have hv : 0 ≤ (1-t i)*(4.2-t i) := mul_nonneg
    (sub_nonneg.mpr (h i).le) (by linarith [(h i).le])
  unfold d
  linarith only [hv]

theorem padded_link (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (a : κ → ι → ℂ) (i j : κ) :
    link (padded a q) i j = interaction a q i j := by
  by_cases hi : i = j
  · simp [hi,link,interaction]
  simp only [link,interaction,hi,↓reduceIte,padded_corr a q (Ne.symm hi),norm_mul,mul_pow,
    Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt (hq j).1,sq_sqrt (hq i).1]
  ring

theorem trial_early (ha : ∀ i, energy (a i) = 1) (h : ∀ i, Scaled (z i) (t i))
    (hc : capRows a t) :
    (∑ i, ∑ j, interaction a t i j*J (coef (z i) (t i)) (coef (z j) (t j))) ≤
      log (avg a (retain (fun i => trial (z i))) univ) := by
  let c i := coef (z i) (t i)
  let x i := trial (z i)
  have hq := retain_ok (x:=x) (fun i => (Radial.valid (h i).nonneg).px.le)
  have hh i : c i ∈ Set.Icc (0:ℝ) ρ := by
    have hh := (h i).bounds
    unfold c ρ
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have hl (i j) : link (padded a (retain x)) i j = c i*c j*interaction a t i j := by
    rw [padded_link hq]
    unfold c coef interaction retain x
    have := (h i).pos
    have := (h j).pos
    field_simp
  have he := early_price (padded_energy ha hq) hh (inter_nn h a) (inter_swap a t)
    (spent_max h hc) hl
  simpa [avg_pad a hq] using he

def selected (z : κ → ℝ) := univ.filter fun i => z i ≤ 16/9

theorem trial_late (ha : ∀ i, energy (a i) = 1) (h : ∀ i, Scaled (z i) (t i))
    (hc : capRows a t) :
    (∑ i, ∑ j, interaction a t i j*bonus (z i) (z j)) ≤
      log (avg a 1 univ)-log (avg a (retain (fun i => offset (z i))) univ) := by
  let S := selected z
  have hS (i : κ) : i ∈ S ↔ z i ≤ 16/9 := by simp [S,selected]
  have hT (i j : κ) (hi : i ∈ S) (hj : j ∈ S) :
      interaction a t i j = link a i j := by
    rw [interaction,(h i).eq_one ((hS i).mp hi),(h j).eq_one ((hS j).mp hj),one_mul,one_mul]
  have hd : ∀ i ∈ S, ∑ j ∈ S, link a i j ≤ d := by
    intro i hi
    simp_rw [show (∑ j ∈ S, link a i j) = ∑ j ∈ S, interaction a t i j from
      sum_congr rfl fun j hj => (hT i j hi hj).symm]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun j _ _ => inter_nn h a i j)).trans (spent_max h hc i)
  have he : retain (fun i => offset (z i)) = schedule S ρ := by
    funext i
    simp only [retain,schedule,hS,offset]
    split <;> norm_num [ρ]
  rw [he]
  apply le_trans _ (late_price ha hd)
  rw [mul_sum]
  unfold S selected
  rw [sum_filter]
  apply le_of_eq
  refine sum_congr rfl fun i _ => ?_
  split
  next hi =>
    rw [mul_sum,sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : z j ≤ 16/9
    · simp [bonus,hi,hj,hT i j ((hS i).mpr hi) ((hS j).mpr hj),mul_comm]
    simp [bonus,hj]
  next hi => simp [bonus,hi]

end OrdinaryLieb.Gauss
