module
public import OrdinaryLieb.CostProfile

/-! A left-endpoint comparison with an explicit antiderivative on a mesh of size 1/b. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {b q l d i j : ℕ} {x y z v u s t r : ℝ}

open Real
open Energy (ent)

theorem mesh_one {F G : ℝ → ℝ} {a e : ℝ} (_hb : 0 < (b:ℝ))
    (h : a < e) (hw : e-a = (b:ℝ)⁻¹)
    (hd : ∀ y ∈ Set.Icc a e, HasDerivAt F (G y) y)
    (hu : ∀ y ∈ Set.Ioo a e, G y ≤ x) :
    (b:ℝ) * (F e-F a) ≤ x := by
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope F G h
    (fun i hi => (hd i hi).continuousAt.continuousWithinAt)
    (fun i hi => hd i (Set.Ioo_subset_Icc_self hi))
  rw [hw,div_inv_eq_mul,mul_comm] at he
  exact he.symm.trans_le (hu _ hy)

theorem log_mesh (F G : ℝ → ℝ) (f : ℕ → ℝ) (hb : 0 < (b:ℝ)) (hd : d ≤ q)
    (hp : ∀ i ∈ Ico d q, 0 < f i)
    (hf : ∀ y ∈ Set.Icc ((d:ℝ)/b) ((q:ℝ)/b), HasDerivAt F (G y) y)
    (hg : ∀ i ∈ Ico d q, G ((i:ℝ)/b) ≤ log (f i))
    (ha : AntitoneOn G (Set.Icc ((d:ℝ)/b) ((q:ℝ)/b))) :
    b * (F ((q:ℝ)/b)-F ((d:ℝ)/b)) ≤ log (∏ i ∈ Ico d q, f i) := by
  rw [log_prod (fun i hi => (hp i hi).ne')]
  let p (i : ℕ) := (i:ℝ)/b
  have h (i) (hi : i ∈ Ico d q) :
      (b:ℝ) * (F (p (i+1)) - F (p i)) ≤ log (f i) := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    have hm : StrictMono p := fun i j h => div_lt_div_of_pos_right (by exact_mod_cast h) hb
    have he := Set.Icc_subset_Icc (hm.monotone h₁) (hm.monotone (Nat.succ_le_of_lt h₂))
    exact mesh_one hb (hm (Nat.lt_succ_self _)) (by unfold p;push_cast;ring)
      (fun _ hu => hf _ (he hu)) fun y hy =>
        (ha (he (Set.left_mem_Icc.mpr (hm (Nat.lt_succ_self i)).le)) (he (Set.Ioo_subset_Icc_self hy))
          hy.1.le).trans (hg _ hi)
  have he := sum_le_sum h
  rwa [← mul_sum,sum_Ico_sub (fun i => F (p i)) hd] at he

theorem log_mesh_range (F G : ℝ → ℝ) (f : ℕ → ℝ) (hb : 0 < (b:ℝ))
    (hp : ∀ i < q, 0 < f i)
    (hf : ∀ y ∈ Set.Icc 0 ((q:ℝ)/b), HasDerivAt F (G y) y)
    (hg : ∀ i < q, G ((i:ℝ)/b) ≤ log (f i))
    (ha : AntitoneOn G (Set.Icc 0 ((q:ℝ)/b))) :
    b * (F ((q:ℝ)/b)-F 0) ≤ log (∏ i ∈ range q, f i) := by
  simpa using log_mesh F G f hb (Nat.zero_le q) (fun i hi => hp i (mem_Ico.mp hi).2)
    (by simpa using hf) (fun i hi => hg i (mem_Ico.mp hi).2) (by simpa using ha)

theorem ent_deriv (hx : 0 < x) : HasDerivAt ent (log x+1) x :=
  Real.hasDerivAt_mul_log hx.ne'

def start (u v : ℝ) := ent (v+u)-ent v
def inc (d p u : ℝ) := start u p - start u d

theorem start_deriv (hv : 0 < v) (hu : 0 < v+u) :
    HasDerivAt (start u) (log ((v+u)/v)) v := by
  rw [log_div hu.ne' hv.ne']
  have he := ((ent_deriv hu).comp v ((hasDerivAt_id' v).add_const u)).sub (ent_deriv hv)
  convert he using 1
  · rfl
  ring

end OrdinaryLieb.Spectral
