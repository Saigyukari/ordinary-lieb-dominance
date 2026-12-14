module
public import OrdinaryLieb.ColorTangent
public import OrdinaryLieb.ColorConclusion

/-! The unconditional energy polynomial bound in the analytic region. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Energy
open Real Young Colors Envelope
variable {n h w : ℕ} {Λ : n.Partition} {p : Line} {x : ℝ}

theorem Line.Applies.relative (f : p.Applies h w) (v : Window Λ h w) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ p.t ∧ (n:ℝ) = (1+x)*(h:ℝ)^2 := by
  have hp : 0 < (h:ℝ) := Nat.cast_pos.mpr v.pos
  refine ⟨(n:ℝ)/(h:ℝ)^2-1,sub_nonneg.mpr ((one_le_div (by positivity)).mpr
    (by exact_mod_cast v.size.1)),?_,?_⟩
  · rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    have he : (n:ℝ) ≤ h*(w:ℝ) := by exact_mod_cast v.size.2
    linarith only [he,mul_le_mul_of_nonneg_left f.width hp.le]
  · field_simp
    ring

theorem Line.Applies.price (f : p.Applies h w) (v : Window Λ h w) :
    Colors.price Λ h w ≤ p.logW n := by
  obtain ⟨x,hx,hr,he⟩ := f.relative v
  have e := f.listed
  have d := e.analytic
  have hp : 0 < (h:ℝ) := Nat.cast_pos.mpr v.pos
  have h5 : 5 ≤ h := by exact_mod_cast (show (5:ℝ) ≤ h by linarith [d.H,f.height])
  have hn : 0 < (n:ℝ) := by rw [he]; positivity
  have hN : p.N ≤ (h:ℝ)^2 := pow_le_pow_left₀ (by linarith [d.H]) f.height 2
  have hm := log_le_log (show 0 < 1+x by positivity)
    (show 1+x ≤ (n:ℝ)/p.N by
      rw [le_div_iff₀ d.Npos,he]
      exact mul_le_mul_of_nonneg_left hN (by positivity))
  have hs := mul_le_mul_of_nonneg_left hm (mul_pos hn d.dpos).le
  have hl : log n = log (1+x)+2*log h := by
    rw [he,log_mul (by positivity) (by positivity),log_pow]
    norm_num
  have hu : log ((h+w).choose h:ℝ) ≤ (2+p.t)*h*log 2-log h/2-0.549 := by
    refine (binomial h5 v.hw).trans ?_
    have h₂ : 0 ≤ log 2 := log_nonneg (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right f.width h₂]
  have hd := stirling_low (Nat.cast_pos.mp hn)
  rw [hl] at hd
  have ha := e.fee_bound f.height
  have hb := cost_ext v f.width e.test.tp he hr
  have hc := core v.pos
  have ht := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (h:ℝ)) (e.surplus_le hx hr)
  have hv : 0 ≤ log (1+x) := log_nonneg (by linarith)
  unfold surplus at ht
  unfold Colors.price logW
  rw [he] at hs hd hb ⊢
  linear_combination hu+hd+ha+2*hb+hc+ht+hs+hv/2

theorem Line.Applies.return_bound (f : p.Applies h w) (v : Window Λ h w) :
    coloredReturns (S Λ) (1/2) 2 ≤ exp (p.logW n) :=
  (price_upper v).trans (exp_le_exp.mpr (f.price v))

theorem energy_bound (v : Window Λ h w) (r : Region h w) {E : ℝ} (he : 0 ≤ E) :
    poly (D (S Λ)) n E ≤ exp (lower n E) :=
  polynomial v r (fun _ f => f.return_bound v) he

end OrdinaryLieb.Energy
