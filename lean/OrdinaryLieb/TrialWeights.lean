module
public import OrdinaryLieb.LogControl

/-! Verification of the hypotheses on the comparison weights. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Envelope.Profile
variable {p : Profile} {n h w m : ℕ} {z : ℝ}

def θ (p : Profile) (h n m : ℕ) := share n m (p.ratio h n (m-1)) (p.ratio h n m)

theorem θ_zero (p : Profile) (h n : ℕ) : p.θ h n 0 = 0 := by simp [θ,share]

theorem Fits.θ_unit (s : Fits p n h w z) (a : Valid p) (t : Trial p) (hm : m < n) :
    0 ≤ p.θ h n m ∧ p.θ h n m ≤ 1 :=
  share_bounds (Nat.cast_nonneg m) (Nat.cast_lt.mpr hm) (s.ratio_pos a t _) (s.ratio_pos a t _)

theorem Fits.θ_half (s : Fits p n h w z) (a : Valid p) (t : Trial p) (hm : m < n)
    (hl : 2*m+1 ≤ n) : p.θ h n m ≤ 1/2 := by
  cases m with
  | zero => rw [θ_zero]; norm_num
  | succ m =>
    exact share_le (Nat.cast_nonneg _) (Nat.cast_lt.mpr hm) (s.ratio_pos a t _)
      (s.ratio_pos a t _) (by exact_mod_cast hl) (a.ratio_drop _ _ _) (s.ratio_low a t _)

theorem Fits.θ_near (s : Fits p n h w z) (a : Valid p) (t : Trial p) (hm : m < n) :
    |p.θ h n m - (m:ℝ)/n| ≤ 0.0045 := by
  cases m with
  | zero => rw [θ_zero]; norm_num
  | succ m =>
    apply share_near (Nat.cast_nonneg _) (Nat.cast_lt.mpr hm) (s.ratio_low a t _) (s.ratio_low a t _)
    rw [Nat.succ_sub_one]
    have he : 1/(n:ℝ) ≤ 0.014 := by
      rw [div_le_iff₀ (s.n_pos a)]
      linarith [s.area a,(s.n_bounds a).1]
    exact abs_le.mpr ⟨by linarith [s.ratio_rise a t hm.le],(a.ratio_drop _ _ _).trans he⟩

theorem Fits.curvature (s : Fits p n h w z) (a : Valid p) :
    (n:ℝ)*(p.b/((h:ℝ)^2)^2) ≤ 0.78 := by
  have ht := s.h_pos a
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hh := mul_le_mul (s.n_bounds a).2 a.b_cap a.b_nonneg (by positivity)
  linarith only [hh,sq_nonneg (h:ℝ),mul_le_mul_of_nonneg_right (s.area a) (sq_nonneg (h:ℝ))]

theorem Fits.θ_step (s : Fits p n h w z) (a : Valid p) (t : Trial p) (hm : m+1 < n) :
    0 ≤ p.θ h n (m+1)-p.θ h n m ∧ p.θ h n (m+1)-p.θ h n m ≤ 0.016 := by
  have hl : m < n := by omega
  constructor
  · rw [sub_nonneg]
    cases m with
    | zero =>
      rw [θ_zero]
      exact (s.θ_unit a t hm).1
    | succ k =>
      rw [θ,θ,Nat.succ_sub_one,Nat.succ_sub_one,Nat.cast_succ (k+1)]
      apply share_mono (Nat.cast_nonneg _) (by exact_mod_cast hm)
        (s.ratio_pos a t _) (s.ratio_pos a t _) (s.ratio_pos a t _)
        (div_nonneg a.b_nonneg (sq_nonneg _)) ((s.curvature a).trans (s.ratio_low a t _))
      simpa only [mul_div_assoc] using a.ratio_diff h n k
  have he : 1/(n:ℝ) ≤ 0.006 := by
    rw [div_le_iff₀ (s.n_pos a)]
    linarith [s.area a,(s.n_bounds a).1]
  have h₁ := (abs_le.mp (s.θ_near a t hl)).1
  have h₂ := (abs_le.mp (s.θ_near a t hm)).2
  rw [Nat.cast_succ,add_div] at h₂
  linarith

end OrdinaryLieb.Envelope.Profile
