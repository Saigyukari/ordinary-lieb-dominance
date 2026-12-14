module
public import OrdinaryLieb.LateComparison

/-! Bounds on the trial ratios. The minimum of the two quadratics is
increasing after adding m/n, with a controlled slope and second difference. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Envelope.Profile

def slope (p : Profile) := max (p.a+2*p.b*p.u) (p.A+2*p.B*(1+p.z₁))
def cap (p : Profile) := (1+p.t/2)^2

structure Trial (p : Profile) : Prop where
  slope_max : p.slope ≤ 0.014*p.h₀^2
  low : ∀ x : ℝ, 0 ≤ x → 0.78 ≤ 1-x+p.P ((1+p.z₀)*x)
  high : ∀ x : ℝ, 0.497 ≤ x → p.cap ≤ 2.12*(1+p.z₀)*(1-x+p.P ((1+p.z₀)*x))

variable {p : Profile} {z x y M N V : ℝ} {n h w m : ℕ}

theorem Valid.P_mono (a : Valid p) (hx : 0 ≤ x) (hxy : x ≤ y) : p.P x ≤ p.P y :=
  mul_le_mul hxy (a.d_mono hxy) (a.d_pos hx).le (hx.trans hxy)

theorem Valid.P_early (a : Valid p) (hx : x ≤ p.u) :
    p.P x = p.a*x+p.b*x^2 := by rw [P,a.d_early hx]; ring

theorem Valid.P_late (a : Valid p) (hx : p.u ≤ x) :
    p.P x = p.A*x+p.B*x^2 := by rw [P,a.d_late hx]; ring

theorem P_first (p : Profile) (hx : 0 ≤ x) : p.P x ≤ p.a*x+p.b*x^2 :=
  (mul_le_mul_of_nonneg_left (show p.d x ≤ p.a+p.b*x from min_le_left _ _) hx).trans_eq (by ring)

theorem P_second (p : Profile) (hx : 0 ≤ x) : p.P x ≤ p.A*x+p.B*x^2 :=
  (mul_le_mul_of_nonneg_left (show p.d x ≤ p.A+p.B*x from min_le_right _ _) hx).trans_eq (by ring)

theorem Valid.slope_early (a : Valid p) (hxy : x ≤ y) (hy : y ≤ p.u) :
    p.P y-p.P x ≤ p.slope*(y-x) := by
  rw [a.P_early hy,a.P_early (hxy.trans hy)]
  have hh : p.a+p.b*(x+y) ≤ p.slope :=
    le_trans (b := p.a+2*p.b*p.u) (by linarith [mul_le_mul_of_nonneg_left (show x+y ≤ 2*p.u by linarith) a.b_nonneg]) (le_max_left _ _)
  exact (le_of_eq (by ring : p.a*y+p.b*y^2-(p.a*x+p.b*x^2) =
    (p.a+p.b*(x+y))*(y-x))).trans (mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hxy))

theorem Valid.slope_late (a : Valid p) (hx : p.u ≤ x) (hxy : x ≤ y) (hy : y ≤ 1+p.z₁) :
    p.P y-p.P x ≤ p.slope*(y-x) := by
  rw [a.P_late (hx.trans hxy),a.P_late hx]
  have hh : p.A+p.B*(x+y) ≤ p.slope :=
    le_trans (b := p.A+2*p.B*(1+p.z₁)) (by linarith [mul_le_mul_of_nonneg_left (show x+y ≤ 2*(1+p.z₁) by linarith) a.B]) (le_max_right _ _)
  exact (le_of_eq (by ring : p.A*y+p.B*y^2-(p.A*x+p.B*x^2) =
    (p.A+p.B*(x+y))*(y-x))).trans (mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hxy))

theorem Valid.P_slope (a : Valid p) (hxy : x ≤ y) (hy : y ≤ 1+p.z₁) :
    p.P y-p.P x ≤ p.slope*(y-x) := by
  rcases le_total y p.u with h | h
  · exact a.slope_early hxy h
  rcases le_total p.u x with hu | hu
  · exact a.slope_late hu hxy hy
  linarith only [a.slope_early hu le_rfl,a.slope_late le_rfl h hy]

theorem Valid.P_diff (a : Valid p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    p.P x + p.P (x+2*y) ≤ 2*p.P (x+y)+2*p.b*y^2 := by
  have hh : 0 ≤ x+2*y := by positivity
  rcases le_total (x+y) p.u with h | h
  · rw [a.P_early h]
    linarith only [p.P_first hx,p.P_first hh]
  rw [a.P_late h]
  linarith only [p.P_second hx,p.P_second hh,mul_le_mul_of_nonneg_right a.b (sq_nonneg y)]

def ratio (p : Profile) (h n m : ℕ) := p.r ((h:ℝ)^2) n m

theorem ratio_eq (p : Profile) (h n m : ℕ) :
    p.ratio h n m = 1-(m:ℝ)/n + p.P (scale h m) := rfl

theorem Fits.ratio_base (s : Fits p n h w z) (a : Valid p) (m : ℕ) :
    1-(m:ℝ)/n+p.P ((1+p.z₀)*((m:ℝ)/n)) ≤ p.ratio h n m := by
  have hi := s.n_pos a
  have hj := s.h_pos a
  have hk := a.z₀
  have he : (1+z)*((m:ℝ)/n) = scale h m := by
    have hz := (s.z_bounds a).1
    rw [s.size,scale]
    field_simp
  exact add_le_add le_rfl (a.P_mono (by positivity) ((mul_le_mul_of_nonneg_right
    (add_le_add_right s.start 1) (show 0 ≤ (m:ℝ)/n by positivity)).trans_eq he))

theorem Fits.ratio_low (s : Fits p n h w z) (a : Valid p) (t : Trial p) (m : ℕ) :
    0.78 ≤ p.ratio h n m := (t.low _ (by positivity)).trans (s.ratio_base a m)

theorem Fits.ratio_pos (s : Fits p n h w z) (a : Valid p) (t : Trial p) (m : ℕ) :
    0 < p.ratio h n m := lt_of_lt_of_le (by norm_num) (s.ratio_low a t m)

theorem Fits.ratio_high (s : Fits p n h w z) (a : Valid p) (t : Trial p)
    (hm : 0.497 ≤ (m:ℝ)/n) : p.cap ≤ 2.12*(1+z)*p.ratio h n m := by
  have := a.z₀
  refine (t.high _ hm).trans ?_
  exact mul_le_mul (by linarith [s.start]) (s.ratio_base a m)
    (le_trans (by norm_num) (t.low _ (by positivity))) (by linarith [s.start])

theorem Valid.ratio_drop (a : Valid p) (h n m : ℕ) :
    p.ratio h n m - p.ratio h n (m+1) ≤ 1/(n:ℝ) := by
  rw [ratio_eq,ratio_eq,Nat.cast_succ,add_div]
  linarith [a.P_mono (scale_nonneg ..) (scale_mono h (Nat.le_succ m))]

theorem Fits.ratio_rise (s : Fits p n h w z) (a : Valid p) (t : Trial p) (hm : m+1 ≤ n) :
    p.ratio h n (m+1) - p.ratio h n m ≤ 0.014 := by
  have ht : scale h (m+1) ≤ 1+p.z₁ := by
    apply le_trans _ (add_le_add_right s.stop _)
    rw [scale,div_le_iff₀ (sq_pos_of_pos (s.h_pos a)),← s.size]
    exact Nat.cast_le.mpr hm
  have hi := a.P_slope (scale_mono h (Nat.le_succ m)) ht
  have he : scale h (m+1)-scale h m = 1/(h:ℝ)^2 := by
    rw [scale,scale,Nat.cast_succ,add_div]; ring
  rw [he] at hi
  have hh : 0 < p.h₀ := by linarith [a.h₀]
  have hb : p.slope * (1/(h:ℝ)^2) ≤ 0.014 := by
    rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos (s.h_pos a))]
    linarith [t.slope_max,pow_le_pow_left₀ hh.le s.height 2]
  rw [ratio_eq,ratio_eq,Nat.cast_succ,add_div]
  linarith [show (0:ℝ) ≤ 1/n by positivity]

theorem Valid.ratio_diff (a : Valid p) (h n m : ℕ) :
    p.ratio h n m + p.ratio h n (m+2) ≤ 2*p.ratio h n (m+1)+2*p.b/((h:ℝ)^2)^2 := by
  have he := a.P_diff (scale_nonneg h m) (show 0 ≤ 1/(h:ℝ)^2 by positivity)
  rw [show scale h m+1/(h:ℝ)^2 = scale h (m+1) by
    rw [scale,scale,Nat.cast_succ,add_div],
    show scale h m+2*(1/(h:ℝ)^2) = scale h (m+2) by
      rw [scale,scale]; push_cast; ring] at he
  rw [ratio_eq,ratio_eq,ratio_eq]
  push_cast
  simp only [div_eq_mul_inv,one_mul,inv_pow] at he ⊢
  linarith only [he]

end OrdinaryLieb.Envelope.Profile
