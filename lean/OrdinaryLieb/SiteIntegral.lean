module
public import OrdinaryLieb.LogTest
public import OrdinaryLieb.Refresh

/-! Moving from a scalar calculation to arbitrary Gram vectors.
Every other factor is carried through the resampling of one mode. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Gauss
open MeasureTheory Real Finset Filter

variable {ι κ : Type*} [Fintype ι]

def product (s : Finset κ) (a : κ → ι → ℂ) (x : κ → ℝ) (g : ι → ℂ) :=
  ∏ i ∈ s, (x i + ‖lin (a i) g‖^2)

theorem product_ok (s : Finset κ) (a : κ → ι → ℂ) (x : κ → ℝ) :
    Moments (law ι) (product s a x) :=
  Moments.prod s fun i _ => (Moments.const _).add ((lin_moments (a i)).norm.pow 2)

@[fun_prop] theorem product_continuous (s : Finset κ) (a : κ → ι → ℂ) (x : κ → ℝ) :
    Continuous (product s a x) := by unfold product;fun_prop

theorem defect_local (s : Finset κ) (a : κ → ι → ℂ) (x : κ → ℝ)
    (hx : ∀ j ∈ s, 0 ≤ x j) (i : κ) (hi : i ∈ s) (ha : energy (a i) = 1)
    {y z : ℝ} (ht : Radial.Valid y z (x i)) (g : ι → ℂ) :
    0 ≤ ∫ w : ℂ × ℂ, product s a x (refresh (a i) g w.1) * defect y z (x i) w ∂pair := by
  classical
  let d j := lin (a j) g-lin (a i) g*corr (a j) (a i)
  let c j := corr (a j) (a i)
  have h (j : κ) (u : ℂ) : lin (a j) (refresh (a i) g u) = d j+c j*u := by
    rw [lin_refresh]
    unfold d c
    ring
  have e (w : ℂ × ℂ) : product s a x (refresh (a i) g w.1) =
      (x i+‖w.1‖^2) * ∏ j ∈ s.erase i, (x j+‖d j+c j*w.1‖^2) := by
    unfold product
    rw [← mul_prod_erase _ _ hi,refresh_self ha]
    simp_rw [h]
  simp_rw [e,mul_assoc]
  have he := (defect_test ht).products (s.erase i) d c x
    (fun j hj => hx j (mem_of_mem_erase hj))
  simp_rw [mul_left_comm (x i + _)]
  exact he

theorem defect_single {a : ι → ℂ} (ha : energy a = 1) {y z x : ℝ}
    (ht : Radial.Valid y z x) :
    MemLp (fun w => defect y z x (lin a w.1,w.2)) 2 ((law ι).prod γ) :=
  (defect_ok ht).comp_measurePreserving ((unit_law ha).prod (MeasurePreserving.id γ))

theorem defect_integral (s : Finset κ) (a : κ → ι → ℂ) (x : κ → ℝ)
    (hx : ∀ j ∈ s, 0 ≤ x j) (i : κ) (hi : i ∈ s) (ha : energy (a i) = 1)
    {y z : ℝ} (ht : Radial.Valid y z (x i)) :
    0 ≤ ∫ w, product s a x w.1 * defect y z (x i) (lin (a i) w.1,w.2)
      ∂(law ι).prod γ := by
  have hm : MeasurePreserving
      (fun w : (ι → ℂ) × ℂ × ℂ => (refresh (a i) w.1 w.2.1, w.2.2))
      ((law ι).prod pair) ((law ι).prod γ) :=
    ((refresh_law ha).prod (MeasurePreserving.id γ)).comp
      (measurePreserving_prodAssoc _ _ _).symm
  have hi' := (product_ok s a x).fst.times (defect_single ha ht)
  have h := (hm.integrable_comp hi'.aestronglyMeasurable).mpr hi'
  rw [← transfer hm hi'.aestronglyMeasurable]
  simp only [Function.comp_def, refresh_self ha] at h
  simp_rw [refresh_self ha]
  rw [integral_prod _ h]
  exact integral_nonneg fun g => defect_local s a x hx i hi ha ht g

def difference (a : ι → ℂ) (y z x : ℝ) (g : ι → ℂ) (u : ℂ) :=
  log (y+‖lin a g+u‖^2)-log (x+‖lin a g‖^2)-Δ y z x

@[fun_prop] theorem difference_meas (a : ι → ℂ) (y z x : ℝ) :
    Measurable (fun w : (ι → ℂ) × ℂ => difference a y z x w.1 w.2) := by
  unfold difference
  fun_prop

variable {η : Type*} [Fintype η]

theorem shift_pair (b : η → ℂ) {z : ℝ} (hb : energy b = z) :
    MeasurePreserving (fun w : (ι → ℂ) × (η → ℂ) => (w.1,lin b w.2))
      ((law ι).prod (law η)) ((law ι).prod (γ.map (fun u => (√z:ℂ)*u))) := by
  exact (MeasurePreserving.id _).prod
    (show MeasurePreserving (lin b) (law η) _ from
      ⟨(continuous_lin _).measurable, by rw [lin_law,hb]⟩)

theorem single_pair (ι : Type*) [Fintype ι] (z : ℝ) :
    MeasurePreserving (fun w : (ι → ℂ) × ℂ => (w.1,(√z:ℂ)*w.2))
      ((law ι).prod γ) ((law ι).prod (γ.map (fun u => (√z:ℂ)*u))) :=
  (MeasurePreserving.id _).prod
    (show MeasurePreserving (fun u => (√z:ℂ)*u) γ _ from ⟨by fun_prop,rfl⟩)

theorem pull_two {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} {g : α → β} (h : MeasurePreserving g μ ν)
    {f : β → ℝ} (hf : Measurable f) (hi : MemLp (f ∘ g) 2 μ) : MemLp f 2 ν := by
  rw [← h.map_eq]
  exact (memLp_map_measure_iff hf.aestronglyMeasurable h.measurable.aemeasurable).mpr hi

theorem difference_ok {a : ι → ℂ} (ha : energy a = 1) {b : η → ℂ}
    {y z x : ℝ} (hb : energy b = z) (ht : Radial.Valid y z x) :
    MemLp (fun w => difference a y z x w.1 (lin b w.2)) 2 ((law ι).prod (law η)) := by
  have hu : MemLp (fun w : (ι → ℂ) × ℂ => difference a y z x w.1 w.2) 2
      ((law ι).prod (γ.map (fun u => (√z:ℂ)*u))) := by
    apply pull_two (single_pair ι z) (difference_meas a y z x)
    dsimp only [Function.comp_def,difference]
    have h := defect_single ha ht
    dsimp only [defect] at h
    exact h
  have h := hu.comp_measurePreserving (shift_pair (ι:=ι) b hb)
  dsimp only [Function.comp_def] at h
  exact h

theorem site_bound (s : Finset κ) (a : κ → ι → ℂ) (x : κ → ℝ)
    (hx : ∀ j ∈ s, 0 ≤ x j) (i : κ) (hi : i ∈ s) (ha : energy (a i) = 1)
    {b : η → ℂ} {y z : ℝ} (hb : energy b = z) (ht : Radial.Valid y z (x i)) :
    0 ≤ ∫ w, product s a x w.1 * difference (a i) y z (x i) w.1 (lin b w.2)
      ∂(law ι).prod (law η) := by
  let f := fun w : (ι → ℂ) × ℂ => product s a x w.1 * difference (a i) y z (x i) w.1 w.2
  have hf : Measurable f :=
    ((product_continuous _ _ _).measurable.comp measurable_fst).mul (difference_meas _ _ _ _)
  have h1 := transfer (shift_pair (ι:=ι) b hb) hf.aestronglyMeasurable
  have h2 := transfer (single_pair ι z) hf.aestronglyMeasurable
  exact (defect_integral s a x hx i hi ha ht).trans (h2.trans h1.symm).le

end OrdinaryLieb.Gauss
