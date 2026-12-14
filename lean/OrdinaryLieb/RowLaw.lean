module
public import OrdinaryLieb.TwoRemoval

/-! A local interpolation inequality retaining the negative projection correction. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Gauss
open Real MeasureTheory Finset ComplexConjugate Filter

def R (r : ℝ) := r*(1-r)*V r
def A (r : ℝ) := r^2*(1-r)*(4*V r+ell r)/3
def B (r : ℝ) := r^2*(1-r)*4*(V r+ell r)/3
def U (r : ℝ) := A r+B r
def correction (r x : ℝ) := x^2/(r+(1-r)*x)
def rowTerm (r x y : ℝ) := r*R r-(A r*x+B r*y)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  {a : κ → ι → ℂ} {q : κ → ℝ} {S : Finset κ} {r : ℝ} {i j : κ}

def link (a : κ → ι → ℂ) (i j : κ) : ℝ :=
  if i = j then 0 else ‖corr (a j) (a i)‖^2
def schedule (S : Finset κ) (r : ℝ) (i : κ) := if i ∈ S then r else 1

omit [Fintype κ] in
theorem link_swap (a : κ → ι → ℂ) (i j : κ) : link a i j = link a j i := by
  by_cases hi : i = j
  · rw [hi]
  simp [link,hi,Ne.symm hi,corr_swap (a i) (a j)]

omit [Fintype κ] in
theorem link_nn (a : κ → ι → ℂ) (i j : κ) : 0 ≤ link a i j := by
  unfold link
  split <;> positivity

omit [Fintype κ] in
theorem scheduled (S : Finset κ) (hr : 0 ≤ r) (hu : r ≤ 1) (i : κ) :
    schedule S r i ∈ Set.Icc (0:ℝ) 1 := by
  unfold schedule
  split <;> exact ⟨by linarith,by linarith⟩

theorem cost_pair (ha : ∀ i, energy (a i) = 1)
    (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (hj : q j = r) (hu : r < 1)
    (hne : j ≠ i) :
    link a i j * rowTerm r (loss a q univ i) (loss a q univ j) * avg a q univ ≤
      r * ∫ g, priceTerm (a i) (a j) (q j) g *
        block a q ((univ.erase i).erase j) g ∂law ι := by
  have hr : 0 ≤ r := hj ▸ (hq j).1
  have h2 := two_removal ha hq (mem_univ i) (mem_univ j) hne
  have h3 := reciprocal_block (ha j) a hq ((univ.erase i).erase j)
    (notMem_erase _ _) rfl (hj ▸ hu)
  have h4 : avg a q (univ.erase i) = (1-loss a q univ i)*avg a q univ := by
    rw [loss,sub_sub_cancel,div_mul_cancel₀ _ (avg_pos ha hq univ).ne']
  rw [insert_erase (mem_erase.mpr ⟨hne,mem_univ j⟩),hj,h4] at h3
  have hh := mul_le_mul_of_nonneg_left h2
    (show 0 ≤ V r + ell r by unfold V ell; positivity)
  have he := le_trans (sub_le_sub_right hh _) h3
  simp only [priceTerm,charge,hj,div_eq_mul_inv,mul_assoc]
  simp_rw [integral_const_mul]
  have hw : 0 ≤ 1-r := by linarith
  have hp := mul_le_mul_of_nonneg_left he (show 0 ≤ r*r*‖corr (a j) (a i)‖^2*(1-r) by positivity)
  rw [link,ite_eq_right hne.symm,rowTerm,A,B,R]
  linarith only [hp]


theorem row_law (ha : ∀ i, energy (a i) = 1) (hr : 0 < r) (hu : r < 1)
    (hi : i ∈ S) :
    let x := loss a (schedule S r) univ
    (∑ j ∈ S, link a i j * rowTerm r (x i) (x j)) ≤ x i - correction r (x i) := by
  let q := schedule S r
  let x := loss a q univ
  let W := fun j => link a i j * rowTerm r (x i) (x j)
  let H := fun j g => priceTerm (a i) (a j) (q j) g *
        block a q ((univ.erase i).erase j) g
  have hq : ∀ j, q j ∈ Set.Icc (0:ℝ) 1 := scheduled S hr.le hu.le
  have he : q i = r := by simp [q,schedule,hi]
  have h := projection ha hq (mem_univ i) (by rwa [he])
  unfold bill at h
  rw [he,integral_finsetSum _ (fun j _ =>
    ((price_ok _ _ (hq j)).mul (block_ok _ _ _)).int),mul_sum] at h
  change ∑ j ∈ S, W j ≤ x i - correction r (x i)
  apply le_of_mul_le_mul_right _ (avg_pos ha hq univ)
  apply le_trans _ h
  rw [show ∑ j ∈ S, W j = ∑ j ∈ S.erase i, W j by
    rw [sum_erase_eq_sub hi];simp [W,link],sum_mul]
  calc
    _ ≤ ∑ j ∈ S.erase i, r*∫ g, H j g ∂law ι := by
      apply sum_le_sum
      intro j hj
      exact cost_pair ha hq (by simp [q,schedule,(mem_erase.mp hj).2]) hu (mem_erase.mp hj).1
    _ = ∑ j ∈ univ.erase i, r*∫ g, H j g ∂law ι := by
      apply sum_subset (erase_subset_erase _ (subset_univ S))
      intro j hj hj'
      have ht : j ∉ S := fun hjS => hj' (mem_erase.mpr ⟨(mem_erase.mp hj).1,hjS⟩)
      simp [H,q,priceTerm,charge,schedule,ht]


end OrdinaryLieb.Gauss
