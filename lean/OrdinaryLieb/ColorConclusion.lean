module
public import OrdinaryLieb.Reserve

/-! From the two-color sum and the width range to the complete bound
on the polynomial in the energy. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Energy
open Real Young Envelope
variable {n h w : ℕ} {p : Line} {Λ : n.Partition}

theorem Line.Colored.coefficients (d : Line.Colored p Λ) (v : Window Λ h w) (r : Region h w)
    (hc : p.δ = cutFraction h) : Coefficients n (idx n) (D (S Λ)) := by
  obtain ⟨h₁,h₂⟩ := idx_range d.nmin
  have hp := d.npos
  have he (a : ℕ) : (a:ℝ) = n*((a:ℝ)/n) := (mul_div_cancel₀ _ hp.ne').symm
  have hi : idx n ≤ n/2 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    rw [div_le_iff₀ hp] at h₂
    exact_mod_cast (show (idx n:ℝ)*2 ≤ n by linarith)
  refine ⟨hi,fun a _ => D_nonneg _ a,d.middle (d.check.max.trans h₁) h₂ (he _),?_⟩
  intro a ha
  rcases le_total ((a:ℝ)/n) p.δ with hl|hl
  · left
    exact few v r (hc ▸ (div_le_iff₀ hp).mp hl)
  rcases le_total ((a:ℝ)/n) 0.22 with hr|hr
  · exact Or.inl ((d.middle hl hr (he _)).trans (by norm_num))
  right
  have ht : idx n ≤ a := Nat.cast_le.mp ((div_le_div_iff_of_pos_right hp).mp (h₂.trans hr))
  have hm : (a:ℝ)/n ≤ 0.5 := by
    rw [div_le_iff₀ hp]
    linarith only [show (a:ℝ)*2 ≤ n by exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp ha]
  exact ⟨ht,(mul_le_mul_of_nonneg_right (d.high hr hm (he _))
    (slot_positive (Nat.cast_pos.mp hp) a).le).trans (pay d.nmin ht)⟩

theorem Line.Applies.colored (f : p.Applies h w) (v : Window Λ h w)
    (e : coloredReturns (S Λ) (1/2) 2 ≤ exp (p.logW n)) : p.Colored Λ := by
  have d := f.listed.analytic
  refine ⟨d,?_,e⟩
  exact (pow_le_pow_left₀ (by linarith [d.H]) f.height 2).trans
    (by exact_mod_cast v.size.1)

theorem polynomial (v : Window Λ h w) (r : Region h w)
    (e : ∀ p : Line, p.Applies h w → coloredReturns (S Λ) (1/2) 2 ≤ exp (p.logW n))
    {E : ℝ} (hE : 0 ≤ E) : poly (D (S Λ)) n E ≤ exp (lower n E) := by
  obtain ⟨p,f⟩ := Line.covering r
  have d := f.colored v (e p f)
  exact (d.coefficients v r f.cut).all (Nat.cast_pos.mp d.npos) hE

end OrdinaryLieb.Energy
