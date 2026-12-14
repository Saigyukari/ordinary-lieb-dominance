module
public import OrdinaryLieb.Coefficients

/-! Comparison theorem. Only scalar tests on the parameters and on
the two endpoints enter the hypotheses. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Envelope.Profile
open Young Exchange
variable {n m h w : ℕ} {z : ℝ} {Λ : n.Partition} {p : Profile}

theorem Fits.early_err (s : Fits p n h w z) (a : Valid p) (t : Trial p)
    (hw : Window Λ h w) (hc : Early p z) (hm : m < n) (hu : scale h m ≤ p.u) :
    p.err h Λ m ≤ 0 := by
  apply nonpos_of_mul_nonpos_right _ (mul_pos (s.n_pos a) (s.ratio_pos a t m))
  rw [s.err_identity a t,sub_nonpos,← s.remaining a m]
  have ht := mul_le_mul_of_nonneg_right (early_bound s a hw hc hm hu) (sq_nonneg (h:ℝ))
  rw [s.size]
  linarith only [ht]

theorem Fits.pair_err (s : Fits p n h w z) (a : Valid p) (t : Trial p)
    (hw : Window Λ h w) (hc : Early p z) (hd : Late p z) (hm : m+1 < n) :
    (1-p.θ h n (m+1))*p.err h Λ (m+1) + p.θ h n (m+1)*p.err h Λ m ≤ 0 := by
  rcases le_total (scale h (m+1)) p.u with hu | hu
  · obtain ⟨hv,hv'⟩ := s.θ_unit a t hm
    exact add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hv') (s.early_err a t hw hc hm hu))
      (mul_nonpos_of_nonneg_of_nonpos hv (s.early_err a t hw hc (prev hm)
        ((scale_mono h (Nat.le_succ m)).trans hu)))
  rw [θ,Nat.add_sub_cancel,Nat.cast_succ]
  apply share_pair (by positivity) (by exact_mod_cast hm) (s.ratio_pos a t m)
    (s.ratio_pos a t (m+1))
  have h₁ := s.err_identity a t Λ (m+1)
  rw [Nat.cast_succ] at h₁
  have h₂ := s.err_identity a t Λ m
  apply nonpos_of_mul_nonpos_right _ (s.n_pos a)
  linarith only [late_bound s a hw hd hm hu,congrArg (fun x => (n-(m+1):ℝ)*x) h₁,
    congrArg (fun x => (m+1:ℝ)*x) h₂]

theorem Fits.sequence (s : Fits p n h w z) (a : Valid p) (t : Trial p)
    (hw : Window Λ h w) (hc : Early p z) (hd : Late p z) :
    SequenceBounds (p.relative h Λ) (p.θ h n) (p.err h Λ) n where
  start := relative_zero ..
  pos m hm := div_pos (actual_pos Λ hm) (s.trial_pos a t m)
  init := err_zero p h Λ (Nat.cast_pos.mp (s.n_pos a))
  initθ := θ_zero ..
  step _ hm := relative_step p h Λ hm
  step_pos _ hm := s.err_pos a t Λ hm
  unit _ hm := s.θ_unit a t hm
  variation _ hm := s.θ_step a t hm
  pair _ hm := s.pair_err a t hw hc hd hm
  half _ hm hl := s.θ_half a t hm hl
  cap _ hm hl := s.err_cap a t hw hm hl

theorem comparison (s : Fits p n h w z) (a : Valid p) (t : Trial p)
    (hw : Window Λ h w) (hc : Early p z) (hd : Late p z) (hm : m ≤ n) :
    actual Λ m ≤ Real.exp 0.8 * p.trial h n m ∧
    (2*m ≤ n+1 → actual Λ m ≤ p.trial h n m) := by
  have e := s.sequence a t hw hc hd
  exact ⟨(div_le_iff₀ (s.trial_pos a t m)).mp (e.total m hm),
    fun hl => (div_le_one (s.trial_pos a t m)).mp (e.first_half m hl)⟩

end OrdinaryLieb.Envelope.Profile
