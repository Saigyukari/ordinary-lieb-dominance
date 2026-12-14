module
public import OrdinaryLieb.CrossRatio

/-! The same entropy primitive controls two opposite endpoint sums. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {b q l d i j : ℕ} {x y z v u s t r : ℝ}

open Real
open Energy (ent)

def prim (s u v : ℝ) := start u v - start u (v+s)
def arc (s u d p : ℝ) := prim s u p - prim s u d

theorem prim_deriv (hv : 0 < v) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    HasDerivAt (prim s u) (log (cross v s u)) v := by
  have ht := add_pos_of_pos_of_nonneg hv hs
  rw [cross_eq hv hs hu,log_div (bump_pos hv hu).ne' (bump_pos ht hu).ne',bump_eq hv,bump_eq ht]
  have he := (start_deriv hv (add_pos_of_pos_of_nonneg hv hu)).sub
    ((start_deriv ht (add_pos_of_pos_of_nonneg ht hu)).comp v ((hasDerivAt_id' v).add_const s))
  rw [mul_one] at he
  exact he

theorem log_ascending {f : ℕ → ℝ} (hb : 0 < (b:ℝ)) (hd : d ≤ q)
    (hv : 0 < v) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hc : ∀ i ∈ Ico d q, cross (v+i/b) s u ≤ f i) :
    (b:ℝ) * arc s u (v+(d:ℝ)/b) (v+(q:ℝ)/b) ≤ log (∏ i ∈ Ico d q, f i) := by
  refine log_mesh (fun t => prim s u (v+t)) (fun t => log (cross (v+t) s u)) _ hb hd
    (fun i h => (cross_pos (by positivity) hs hu).trans_le (hc i h)) ?_
    (fun i h => log_le_log (cross_pos (by positivity) hs hu) (hc i h)) ?_
  · intro y hy
    have he := (prim_deriv (show 0 < v+y by linarith [hy.1,show (0:ℝ) ≤ d/b by positivity]) hs hu).comp y
      ((hasDerivAt_id' y).const_add v)
    rw [mul_one] at he
    exact he
  intro y hy z hz he
  have ht : (0:ℝ) ≤ d/b := by positivity
  exact log_le_log (cross_pos (by linarith [hy.1]) hs hu)
    (cross_anti (by linarith [hy.1]) (by linarith) hs hu)

theorem log_descending {f : ℕ → ℝ} (hb : 0 < (b:ℝ)) (hd : d ≤ q)
    (hv : (q:ℝ)/b < v) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hp : ∀ i ∈ Ico d q, 0 < f i)
    (hc : ∀ i ∈ Ico d q, f i ≤ cross (v-i/b) s u) :
    log (∏ i ∈ Ico d q, f i) ≤ (b:ℝ) * arc s u (v-(q:ℝ)/b) (v-(d:ℝ)/b) := by
  have hl := log_mesh (fun t => prim s u (v-t)) (fun t => -log (cross (v-t) s u))
    (fun i => (f i)⁻¹) hb hd (fun i h => inv_pos.mpr (hp i h))
  rw [prod_inv_distrib,log_inv] at hl
  rw [arc,← neg_le_neg_iff,← mul_neg,neg_sub]
  refine hl ?_ ?_ ?_
  · intro y hy
    have he := (prim_deriv (sub_pos.mpr (hy.2.trans_lt hv)) hs hu).comp y
      ((hasDerivAt_id' y).const_sub v)
    rw [mul_neg_one] at he
    exact he
  · intro i hi
    rw [log_inv,neg_le_neg_iff]
    exact log_le_log (hp i hi) (hc i hi)
  intro y hy z hz he
  rw [neg_le_neg_iff]
  exact log_le_log (cross_pos (sub_pos.mpr (hy.2.trans_lt hv)) hs hu)
    (cross_anti (sub_pos.mpr (hz.2.trans_lt hv)) (by linarith) hs hu)

end OrdinaryLieb.Spectral
