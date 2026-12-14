module
public import OrdinaryLieb.WalkScale

/-! The sharp exclusion factor after summing all paths with the
same roots. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Walk
open Energy Finset Matrix
open scoped Classical
variable {C ι : Type} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C]
  {B : Matrix ι ι ℂ} {T : ℝ}

omit [DecidableEq ι] in
theorem pairing (f k : State C ι) :
    ‖∑ s, ∑ g, f g s * k g s‖^2 ≤ energy f * energy k := by
  rw [energy,energy,← Fintype.sum_prod_type' (fun s g => f g s * k g s),
    ← Fintype.sum_prod_type' (fun s g => ‖f g s‖^2),
    ← Fintype.sum_prod_type' (fun s g => ‖k g s‖^2)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq _ (fun p : Finset ι × (C → ι) => ‖f p.2 p.1‖) (fun p : Finset ι × (C → ι) => ‖k p.2 p.1‖)

theorem rooted_bound (h : Bounded B (T/2)) (hT : 0 ≤ T)
    (r : C → ι) (P Q : (C → ι) → ℂ) (hm : mass r Q = mass r P)
    (L : List C) (hl : L.length ≤ spare C ι) :
    ‖rooted B r L P Q‖ ≤ T^L.length * exclusion (spare C ι) L.length * mass r P := by
  obtain ⟨a,b,ha,hb,he,hf⟩ := weights hl
  have hh := (pairing (wave r P a b) (travel B L (wave r Q b a))).trans
    (mul_le_mul_of_nonneg_left (travel_bound h L _) (by rw [energy_wave r P he]; exact mass_nonneg _ _))
  have hs : 0 ≤ scale a b (spare C ι) (spare C ι) L.length := by unfold scale; positivity
  rw [overlap B r P Q a b L hl,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs,
    energy_wave r P he,energy_wave r Q ((add_comm ..).trans he),hm] at hh
  have hn := mass_nonneg r P
  have hu : scale a b (spare C ι) (spare C ι) L.length * ‖rooted B r L P Q‖ ≤
      (T/2)^L.length * mass r P := by
    apply le_of_sq_le_sq _ (by positivity)
    exact hh.trans_eq (by ring)
  have hg := mul_le_mul_of_nonneg_left hu
    (show 0 ≤ 2^L.length*exclusion (spare C ι) L.length by unfold exclusion; positivity)
  rw [← mul_assoc,mul_right_comm (2^L.length:ℝ) (exclusion ..) (scale ..),hf,one_mul] at hg
  refine hg.trans_eq ?_
  rw [div_pow]
  field_simp

end OrdinaryLieb.Walk
