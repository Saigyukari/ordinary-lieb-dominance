module
public import OrdinaryLieb.SeriesUpper

/-! Falling products and the cost of excluding repeated visits. We use
x log x at zero by continuous extension. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Energy
open Real
variable {N l : ℕ} {x y D : ℝ}

def ent (x : ℝ) := x*log x

theorem ent_tangent (hx : 0 ≤ x) (hy : 0 < y) :
    ent y + (1+log y)*(x-y) ≤ ent x := by
  unfold ent
  rcases hx.eq_or_lt with rfl|ht
  · linarith
  have he := log_le_sub_one_of_pos (div_pos hy ht)
  rw [log_div hy.ne' ht.ne',le_sub_iff_add_le,le_div_iff₀ ht] at he
  linarith only [he]

theorem log_tangent (hx : 0 < x) (hy : 0 < y) :
    log x ≤ log y+(x-y)/y := by
  have he := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at he
  rw [sub_div,div_self hy.ne']
  linarith only [he]

theorem ent_mul (hx : 0 ≤ x) (hy : 0 < y) :
    ent (x*y) = y*ent x+x*y*log y := by
  rcases hx.eq_or_lt with rfl|ht
  · simp [ent]
  rw [ent,log_mul ht.ne' hy.ne',ent]
  ring

theorem ent_secant (hx : 0 < x) (hxy : x ≤ y) :
    x*log (4*x) ≤ ent (y+x)-ent y := by
  have hy := hx.trans_le hxy
  have hh := log_tangent (show (0:ℝ) < 2*y by positivity) (add_pos hy hx)
  have hl := log_tangent hy (add_pos hy hx)
  rw [log_mul (by norm_num) hy.ne',← sub_le_iff_le_add',le_div_iff₀ (add_pos hy hx)] at hh
  rw [← sub_le_iff_le_add',le_div_iff₀ (add_pos hy hx)] at hl
  have he : x*log 2 ≤ y*(log (y+x)-log y) := by
    apply le_of_mul_le_mul_left _ (add_pos hy hx)
    linarith only [mul_le_mul_of_nonneg_left hh hx.le,
      mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hxy)]
  have hm := log_le_log (show 0 < 2*x by positivity)
    (show 2*x ≤ y+x by linarith)
  rw [show 4*x = 2*(2*x) by ring,log_mul (by norm_num) (by positivity)]
  unfold ent
  linarith only [he,mul_le_mul_of_nonneg_left hm hx.le]

theorem falling_log (h : l ≤ N) :
    ent N-ent (N-l:ℝ)-l ≤ log (N.descFactorial l:ℝ) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hh : 0 < (N:ℝ)-l := sub_pos.mpr (Nat.cast_lt.mpr h)
    have ht : 0 ≤ (N:ℝ)-((l:ℝ)+1) := sub_nonneg.mpr (by exact_mod_cast h)
    have hi : 0 < (N.descFactorial l:ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by omega),log_mul hh.ne' hi.ne',
      Nat.cast_succ]
    linarith only [ih (by omega),ent_tangent ht hh]

theorem excluded_power (N l : ℕ) :
    0 < ((N:ℝ)+l)^(N+l) ∧ 0 < (↑(N-l):ℝ)^(N-l) ∧ 0 < (N:ℝ)^(2*N) := by
  have he (k : ℕ) : 0 < (k:ℝ)^k := by cases k <;> simp; positivity
  refine ⟨by rw [← Nat.cast_add]; exact he _,he _,?_⟩
  rw [mul_comm,pow_mul]
  exact pow_pos (he N) _

theorem exclusion_pos (N l : ℕ) : 0 < exclusion N l := by
  obtain ⟨hu,hv,hw⟩ := excluded_power N l
  exact sqrt_pos_of_pos (div_pos hw (mul_pos hu hv))

theorem exclusion_log (h : l ≤ N) :
    log (exclusion N l ^ 2) = 2*ent N-ent (N+l:ℝ)-ent (N-l:ℝ) := by
  obtain ⟨hu,hv,hw⟩ := excluded_power N l
  rw [exclusion,sq_sqrt (div_pos hw (mul_pos hu hv)).le,log_div hw.ne' (mul_pos hu hv).ne',
    log_mul hu.ne' hv.ne',log_pow,log_pow,log_pow,Nat.cast_sub h]
  push_cast
  unfold ent
  ring

def adjust (N l : ℕ) (D : ℝ) :=
  exclusion N l ^ 2 * D^l / (N.descFactorial l:ℝ)

theorem adjust_pos (h : l ≤ N) (hd : 0 < D) : 0 < adjust N l D :=
  div_pos (mul_pos (sq_pos_of_pos (exclusion_pos ..)) (pow_pos hd _))
    (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr h))

theorem adjust_log (h : l ≤ N) (hd : 0 < D) :
    log (adjust N l D) ≤ ent N-ent (N+l:ℝ)+l+(l:ℝ)*log D := by
  have hu := sq_pos_of_pos (exclusion_pos N l)
  have hv := pow_pos hd l
  have hw : 0 < (N.descFactorial l:ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr h)
  rw [adjust,log_div (mul_pos hu hv).ne' hw.ne',log_mul hu.ne' hv.ne',
    exclusion_log h,log_pow]
  linarith only [falling_log h]

end OrdinaryLieb.Energy
