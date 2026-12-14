module
public import OrdinaryLieb.OutsidePrice

/-! The last two-label inequalities reduce to three univariate polynomials. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Radial

def J (s t : ℝ) := s*t*(23/120-0.066675*s*t)/(1+0.39312*(s+t))
def pay (s p t q b : ℝ) :=
  ((p+q)/2-b)*(1+0.39312*(s+t)) + s*t*(23/120-0.066675*s*t)

theorem pay_comm (s p t q b : ℝ) : pay s p t q b = pay t q s p b := by unfold pay;ring

theorem pay_iff {s p t q b : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ pay s p t q b ↔ b ≤ (p+q)/2+J s t := by
  unfold pay J
  conv_rhs => rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

theorem diagonal {s : ℝ} (hs : 0.33 ≤ s) (hs' : s ≤ 0.8) :
    0 ≤ pay s (inside s) s (inside s) 0.0485 := by
  unfold pay inside
  rcases le_total s 0.525 with h|h
  · obtain ⟨a,b,ha,hb,hh,he⟩ := homogeneous (by norm_num) hs h
    rw [he]
    field_simp
    ring_nf
    positivity
  · obtain ⟨a,b,ha,hb,hh,he⟩ := homogeneous (by norm_num) h hs'
    rw [he]
    field_simp
    ring_nf
    positivity

theorem mixed_one {s : ℝ} (hs : 0.33 ≤ s) (hs' : s ≤ 0.8) :
    0 ≤ pay 0.2285 0.065 s (inside s) 0.055 := by
  unfold pay inside
  rcases le_total s 0.70 with h|h
  · obtain ⟨a,b,ha,hb,hh,he⟩ := homogeneous (by norm_num) hs h
    rw [he]
    field_simp
    ring_nf
    positivity
  · obtain ⟨a,b,ha,hb,hh,he⟩ := homogeneous (by norm_num) h hs'
    rw [he]
    field_simp
    ring_nf
    positivity

theorem mixed_two {s : ℝ} (hs : 0.33 ≤ s) (hs' : s ≤ 0.8) :
    0 ≤ pay 0.416 0.039 s (inside s) 0.055 := by
  unfold pay inside
  rcases le_total s 0.59 with h|h
  · obtain ⟨a,b,ha,hb,hh,he⟩ := homogeneous (by norm_num) hs h
    rw [he]
    field_simp
    ring_nf
    positivity
  · obtain ⟨a,b,ha,hb,hh,he⟩ := homogeneous (by norm_num) h hs'
    rw [he]
    field_simp
    ring_nf
    positivity

theorem two_inside {s t : ℝ} (hs : 0.33 ≤ s) (hs' : s ≤ 0.8)
    (ht : 0.33 ≤ t) (ht' : t ≤ 0.8) : 0 ≤ pay s (inside s) t (inside t) 0.0485 := by
  let m := (s+t)/2
  have hm : 0.33 ≤ m := by unfold m;linarith
  have hm' : m ≤ 0.8 := by unfold m;linarith
  have hl : 0.33^2 ≤ s*t := by
    rw [sq];exact mul_le_mul hs ht (by norm_num) (by linarith)
  have hu : 0.33^2 ≤ m^2 := by gcongr
  have he : 0 ≤ 0.15*(1+0.78624*m)-23/120+0.066675*(s*t+m^2) := by linarith
  have hd : 0 ≤ m^2-s*t := by unfold m;nlinarith [sq_nonneg (s-t)]
  have hg := add_nonneg (diagonal hm hm') (mul_nonneg hd he)
  unfold m pay inside at *
  linarith only [hg]

theorem with_outside {s t q : ℝ} (hs : 0.2285 ≤ s) (hs' : s ≤ 0.8)
    (ht : 0.2285 ≤ t) (ht' : t ≤ 0.8) (hq : 0 ≤ q)
    (h₁ : 0 ≤ pay 0.2285 0.065 t q 0.055)
    (h₂ : 0 ≤ pay 0.416 0.039 t q 0.055) :
    0 ≤ pay s (outside s) t q 0.055 := by
  have hpos : 0 < 1+0.39312*(s+t) := by linarith
  rcases le_total s 0.416 with he|he
  · have hu : line s ≤ outside s := le_max_right _ _
    have hl : 0 ≤ pay s (line s) t q 0.055 := by
      have hu' : 0 ≤ 0.39312*slope/2+0.066675*t^2 := by unfold slope;positivity
      have h := add_nonneg
        (add_nonneg (mul_nonneg (sub_nonneg.mpr he) h₁)
          (mul_nonneg (sub_nonneg.mpr hs) h₂))
        (mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr he)) hu')
          (by norm_num : 0 ≤ (0.416:ℝ)-0.2285))
      unfold pay line slope at *
      linarith only [h]
    unfold pay at *
    linarith only [hl,mul_le_mul_of_nonneg_right hu hpos.le]
  · have hu : 0.039 ≤ outside s := le_max_left _ _
    have hl : 0 ≤ 0.39312*((0.039+q)/2-0.055)+t*(23/120-0.066675*t*(s+0.416)) := by
      have hh : t*(s+0.416) ≤ 0.8*(0.8+0.416) :=
        mul_le_mul ht' (by linarith) (by linarith) (by norm_num)
      have hh' : 0.12 ≤ 23/120-0.066675*t*(s+0.416) := by linarith
      nlinarith [mul_le_mul ht hh' (by norm_num : (0:ℝ) ≤ 0.12) (by linarith)]
    unfold pay at *
    linarith only [h₂,mul_le_mul_of_nonneg_right hu hpos.le,
      mul_nonneg (sub_nonneg.mpr he) hl]

theorem two_outside {s t : ℝ} (hs : 0.2285 ≤ s) (hs' : s ≤ 0.8)
    (ht : 0.2285 ≤ t) (ht' : t ≤ 0.8) :
    0 ≤ pay s (outside s) t (outside t) 0.055 := by
  apply with_outside hs hs' ht ht' (le_trans (by norm_num : (0:ℝ) ≤ 0.039) (le_max_left _ _))
  · rw [pay_comm]
    apply with_outside ht ht' (by norm_num) (by norm_num) (by norm_num) <;> norm_num [pay]
  · rw [pay_comm]
    apply with_outside ht ht' (by norm_num) (by norm_num) (by norm_num) <;> norm_num [pay]

end OrdinaryLieb.Radial
