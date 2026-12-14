module
public import OrdinaryLieb.CostTest

/-! Two ways of sampling the return. In a growing sample the argument
is the square root of Q times the number of cycles. A zero right endpoint
means that the upper cut is absent. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Tilt
open Envelope Envelope.Profile Real
variable {p : Profile} {n h w : ℕ} {S J z Q L R δ k a : ℝ}

def minSize (p : Profile) := (1+p.z₀)*H₀ p
def maxSize (p : Profile) := (1+p.z₁)*H₀ p
def fixed (p : Profile) (S J : ℝ) :=
  Reference p (S^2) (S^2/(minSize p)^2) (J/S^2)

def upper (p : Profile) (R δ : ℝ) :=
  if R = 0 then δ*maxSize p else min R (δ*maxSize p)

def fraction (p : Profile) (L R δ : ℝ) :=
  let t := min (δ/minSize p) (δ^2/L)
  if R = 0 then t else min (R/minSize p^2) t

def scaled (p : Profile) (Q L R δ k : ℝ) :=
  Reference p (Q*upper p R δ) (Q*fraction p L R δ) (k/Q)

theorem min_pos (u : Valid p) : 0 < minSize p :=
  mul_pos (by linarith [u.z₀]) (zero_area u)

theorem min_bound (f : Fits p n h w z) (u : Checked p) : minSize p ≤ n := by
  have d : Instance p n h := ⟨u,_,_,f⟩
  exact (mul_le_mul (add_le_add_right f.start 1) (area_lower d)
    (zero_area u.valid).le (by linarith [u.valid.z₀,f.start])).trans_eq f.size.symm

theorem fixed.bound (e : fixed p S J) (f : Fits p n h w z) (u : Checked p) (hs : 0 < S) :
    Sample n S ∧ F n (p.trial h n) S ≤ J := by
  have d : Instance p n h := ⟨u,_,_,f⟩
  have hh := min_pos u.valid
  have hi : S^2 ≤ S^2/minSize p^2*(n:ℝ)^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le (min_bound f u) _) (sq_nonneg _)
  have hJ := Reference.bound e d hs
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_area u.valid).le (area_lower d) _)
      (sq_nonneg _)) hi
  rw [div_mul_cancel₀ _ (by positivity)] at hJ
  exact hJ

structure Slice (n : ℕ) (a L R δ : ℝ) : Prop where
  pos : 0 < L
  low : L ≤ a
  high : R = 0 ∨ a ≤ R
  d : 0 < δ
  cut : a ≤ δ*n

theorem Slice.area (b : Slice n a L R δ) (f : Fits p n h w z) (u : Checked p) :
    a*H₀ p^2 ≤ upper p R δ*((h:ℝ)^2)^2 := by
  have d : Instance p n h := ⟨u,_,_,f⟩
  have hh := zero_area u.valid
  have hp : 0 ≤ 1+p.z₁ := by linarith [f.start,f.stop,u.valid.z₀]
  have hl : a*H₀ p^2 ≤ δ*maxSize p*((h:ℝ)^2)^2 := by
    have he : a ≤ δ*((1+p.z₁)*(h:ℝ)^2) := b.cut.trans (mul_le_mul_of_nonneg_left
      (f.size.le.trans (mul_le_mul_of_nonneg_right (add_le_add_right f.stop 1)
        (sq_nonneg _))) b.d.le)
    unfold maxSize
    have h₁ := mul_le_mul_of_nonneg_right he (sq_nonneg (H₀ p))
    have h₂ := mul_le_mul_of_nonneg_left (area_lower d)
      (mul_nonneg (mul_nonneg b.d.le hp) (mul_nonneg hh.le (sq_nonneg (h:ℝ))))
    linarith only [h₁,h₂]
  unfold upper
  split
  · exact hl
  next hr =>
    rw [min_mul_of_nonneg _ _ (sq_nonneg _)]
    exact le_min (mul_le_mul (b.high.resolve_left hr) (pow_le_pow_left₀ hh.le (area_lower d) _)
      (sq_nonneg _) ((b.pos.trans_le b.low).le.trans (b.high.resolve_left hr))) hl

theorem Slice.size (b : Slice n a L R δ) (f : Fits p n h w z) (u : Checked p) :
    a ≤ fraction p L R δ*(n:ℝ)^2 := by
  have hh := min_pos u.valid
  have hn := min_bound f u
  have hp := hh.trans_le hn
  have ha := b.pos.trans_le b.low
  have hd := b.d
  have ht : a ≤ min (δ/minSize p) (δ^2/L)*(n:ℝ)^2 := by
    rw [min_mul_of_nonneg _ _ (sq_nonneg _),le_min_iff]
    constructor
    · rw [div_mul_eq_mul_div,le_div_iff₀ hh]
      linarith only [mul_le_mul_of_nonneg_right b.cut hh.le,
        mul_le_mul_of_nonneg_left hn (mul_pos hd hp).le]
    · rw [div_mul_eq_mul_div,le_div_iff₀ b.pos,← mul_pow]
      exact (mul_le_mul_of_nonneg_left b.low ha.le).trans
        ((sq a).ge.trans (pow_le_pow_left₀ ha.le b.cut _))
  unfold fraction
  dsimp only
  split
  · exact ht
  next hr =>
    rw [min_mul_of_nonneg _ _ (sq_nonneg _),le_min_iff]
    refine ⟨?_,ht⟩
    have hr' := b.high.resolve_left hr
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact mul_le_mul hr' (pow_le_pow_left₀ hh.le hn _) (sq_nonneg _) (ha.le.trans hr')

theorem scaled.bound (e : scaled p Q L R δ k) (f : Fits p n h w z) (u : Checked p)
    (hq : 0 < Q) (b : Slice n a L R δ) :
    Sample n (√(Q*a)) ∧ F n (p.trial h n) (√(Q*a)) ≤ k*a := by
  have ha := mul_pos hq (b.pos.trans_le b.low)
  have hg : (√(Q*a))^2*H₀ p^2 ≤ Q*upper p R δ*((h:ℝ)^2)^2 := by
    rw [sq_sqrt ha.le,mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (b.area f u) hq.le
  have hj : (√(Q*a))^2 ≤ Q*fraction p L R δ*(n:ℝ)^2 := by
    rw [sq_sqrt ha.le,mul_assoc]
    exact mul_le_mul_of_nonneg_left (b.size f u) hq.le
  have he := Reference.bound e ⟨u,_,_,f⟩ (sqrt_pos_of_pos ha) hg hj
  rw [sq_sqrt ha.le,← mul_assoc,div_mul_cancel₀ _ hq.ne'] at he
  exact he

end OrdinaryLieb.Tilt
