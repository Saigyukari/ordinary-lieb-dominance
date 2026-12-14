module
public import OrdinaryLieb.ScaledCycles

/-! Dominance of each coefficient up to the color transition. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Energy
open Young Tilt Envelope
variable {n h w a : ℕ} {Λ : n.Partition}

def cutFraction (h : ℕ) : ℝ := if h < 25 then 0.11 else 0.125

theorem fraction_bounds (h : ℕ) :
    0.11 ≤ cutFraction h ∧ cutFraction h ≤ 0.125 := by
  unfold cutFraction; split <;> norm_num

theorem short_cut (v : Window Λ h w) (hc : (a:ℝ) ≤ cutFraction h*n) (ha : a ≤ 62) :
    (a:ℝ) ≤ 0.11*n := by
  unfold cutFraction at hc
  split at hc
  · exact hc
  next hh =>
    have hn : 625 ≤ n := (show 625 ≤ h^2 by nlinarith).trans v.size.1
    linarith only [show (a:ℝ) ≤ 62 by exact_mod_cast ha,
      show (625:ℝ) ≤ n by exact_mod_cast hn]

theorem few (v : Window Λ h w) (r : Region h w)
    (hc : (a:ℝ) ≤ cutFraction h*n) : D (S Λ) a ≤ 1 := by
  obtain ⟨p,d,f⟩ := region_profile v r
  have hn := (f.area d.checked.valid).trans (f.n_bounds d.checked.valid).1
  have hm : (a:ℝ) ≤ 0.125*n := hc.trans (mul_le_mul_of_nonneg_right
    (fraction_bounds _).2 (Nat.cast_nonneg _))
  rcases eq_zero_or_pos a with rfl|ha
  · rw [D_zero]
  obtain ⟨h₁,h₂,h₃⟩ := fixed_returns v f d
  by_cases h : a ≤ 1
  · exact fixed_one.use h₁ ha ha h (by linarith only [hn,show (a:ℝ) ≤ 1 by exact_mod_cast h])
  by_cases h : a ≤ 6
  · exact fixed_few.use h₂ ha (by omega) h (by linarith only [hn,show (a:ℝ) ≤ 6 by exact_mod_cast h])
  by_cases h : a ≤ 25
  · exact fixed_mid.use h₃ ha (by omega) h (by linarith only [short_cut v hc (by omega)])
  by_cases h : a ≤ 62
  · have hi := short_cut v hc h
    have hl : (26:ℝ) ≤ a := by exact_mod_cast (show 26 ≤ a by omega)
    exact scaled_one.use (scaled_return v f d (six d).first (by norm_num)
      ⟨by norm_num,hl,Or.inr (by exact_mod_cast h),by norm_num,hi⟩) hl (by linarith only [hi])
  by_cases h : a ≤ 149
  · have hl : (63:ℝ) ≤ a := by exact_mod_cast (show 63 ≤ a by omega)
    exact scaled_two.use (scaled_return v f d (six d).next (by norm_num)
      ⟨by norm_num,hl,Or.inr (by exact_mod_cast h),by norm_num,hm⟩) hl (by linarith only [hm])
  have hl : (150:ℝ) ≤ a := by exact_mod_cast (show 150 ≤ a by omega)
  exact scaled_three.use (scaled_return v f d (six d).last (by norm_num)
    ⟨by norm_num,hl,Or.inl rfl,by norm_num,hm⟩) hl (by linarith only [hm])

end OrdinaryLieb.Energy
