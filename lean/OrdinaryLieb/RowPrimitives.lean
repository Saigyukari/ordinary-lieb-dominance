module
public import OrdinaryLieb.RowSum
public import OrdinaryLieb.Integration

/-! Antiderivatives and rational bounds for the interpolation weights. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Gauss
open Real
variable {r : ℝ}

def mass (r : ℝ) :=
  (1/2)*r^2 +
  (-1/3)*r^3 +
  (1/2/4)*r^4 +
  (-1/2/5)*r^5

set_option maxHeartbeats 800000 in
theorem mass_deriv (_hr : 0 ≤ r) : HasDerivAt mass (R r) r := by
  have h := hasDerivAt_id' r
  have he := (((((h.fun_pow 2).const_mul (1/2)).add
    ((h.fun_pow 3).const_mul (-1/3))).add
    ((h.fun_pow 4).const_mul (1/2/4))).add
    ((h.fun_pow 5).const_mul (-1/2/5)))
  convert he using 1
  · rfl
  unfold R V
  norm_num
  ring

def first (r : ℝ) :=
  (-10/3/1)*r^1 +
  (10/3/2)*r^2 +
  (1/3)*r^3 +
  (-19/9/4)*r^4 +
  (7/9/5)*r^5 +
  (-4/3/6)*r^6 +
  (10/3)*log (1+r)

set_option maxHeartbeats 800000 in
theorem first_deriv (hr : 0 ≤ r) : HasDerivAt first (U r) r := by
  have h := hasDerivAt_id' r
  have hl := (h.const_add 1).log (by positivity)
  have he := ((((((((h.fun_pow 1).const_mul (-10/3/1)).add
    ((h.fun_pow 2).const_mul (10/3/2))).add
    ((h.fun_pow 3).const_mul (1/3))).add
    ((h.fun_pow 4).const_mul (-19/9/4))).add
    ((h.fun_pow 5).const_mul (7/9/5))).add
    ((h.fun_pow 6).const_mul (-4/3/6))).add
    (hl.const_mul (10/3)))
  convert he using 1
  · rfl
  simp only [U,A,B,ell,V]
  field_simp
  ring

def mixed (r : ℝ) :=
  (10/1)*r^1 +
  (-10/2)*r^2 +
  (10/3)*r^3 +
  (-17/3/4)*r^4 +
  (2/9/5)*r^5 +
  (31/18/6)*r^6 +
  (-11/3/7)*r^7 +
  (25/9/8)*r^8 +
  (-19/18/9)*r^9 +
  (2/3/10)*r^10 +
  (-10)*log (1+r)

set_option maxHeartbeats 800000 in
theorem mixed_deriv (hr : 0 ≤ r) : HasDerivAt mixed (U r*R r) r := by
  have h := hasDerivAt_id' r
  have hl := (h.const_add 1).log (by positivity)
  have he := ((((((((((((h.fun_pow 1).const_mul (10/1)).add
    ((h.fun_pow 2).const_mul (-10/2))).add
    ((h.fun_pow 3).const_mul (10/3))).add
    ((h.fun_pow 4).const_mul (-17/3/4))).add
    ((h.fun_pow 5).const_mul (2/9/5))).add
    ((h.fun_pow 6).const_mul (31/18/6))).add
    ((h.fun_pow 7).const_mul (-11/3/7))).add
    ((h.fun_pow 8).const_mul (25/9/8))).add
    ((h.fun_pow 9).const_mul (-19/18/9))).add
    ((h.fun_pow 10).const_mul (2/3/10))).add
    (hl.const_mul (-10)))
  convert he using 1
  · rfl
  simp only [U,A,B,ell,V,R]
  field_simp
  ring

def second (r : ℝ) :=
  (-40/27/1)*r^1 +
  (340/27/2)*r^2 +
  (-640/27/3)*r^3 +
  (940/27/4)*r^4 +
  (-733/27/5)*r^5 +
  (266/27/6)*r^6 +
  (-233/81/7)*r^7 +
  (-482/81/8)*r^8 +
  (505/81/9)*r^9 +
  (-56/27/10)*r^10 +
  (16/9/11)*r^11 +
  (-260/27)*log (1+r) +
  (-100/9)*(1+r)⁻¹

set_option maxHeartbeats 800000 in
theorem second_deriv (hr : 0 ≤ r) : HasDerivAt second ((U r)^2) r := by
  have h := hasDerivAt_id' r
  have hl := (h.const_add 1).log (by positivity)
  have hi := (h.const_add 1).inv (by positivity)
  have he := ((((((((((((((h.fun_pow 1).const_mul (-40/27/1)).add
    ((h.fun_pow 2).const_mul (340/27/2))).add
    ((h.fun_pow 3).const_mul (-640/27/3))).add
    ((h.fun_pow 4).const_mul (940/27/4))).add
    ((h.fun_pow 5).const_mul (-733/27/5))).add
    ((h.fun_pow 6).const_mul (266/27/6))).add
    ((h.fun_pow 7).const_mul (-233/81/7))).add
    ((h.fun_pow 8).const_mul (-482/81/8))).add
    ((h.fun_pow 9).const_mul (505/81/9))).add
    ((h.fun_pow 10).const_mul (-56/27/10))).add
    ((h.fun_pow 11).const_mul (16/9/11))).add
    (hl.const_mul (-260/27))).add
    (hi.const_mul (-100/9)))
  convert he using 1
  · rfl
  simp only [U,A,B,ell,V]
  field_simp
  ring

theorem mass_value : mass 1 - mass 0 = 23/120 := by norm_num [mass]
theorem mass_late : mass 1 - mass ρ = 8963/375000 := by norm_num [mass,ρ]

theorem first_value : first 1 - first 0 ≤ 0.383 := by
  norm_num [first]
  linarith [log_two_lt_d9]

theorem mixed_value : mixed 1 - mixed 0 ≤ 0.0895 := by
  norm_num [mixed]
  linarith [log_two_gt_d9]

theorem second_value : second 1 - second 0 ∈ Set.Icc (0.202:ℝ) 0.2027 := by
  norm_num [second,Set.mem_Icc]
  constructor <;> linarith [log_two_gt_d9,log_two_lt_d9]

end OrdinaryLieb.Gauss
