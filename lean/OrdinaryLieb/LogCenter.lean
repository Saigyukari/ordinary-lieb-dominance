module
public import OrdinaryLieb.Stirling

/-! A discrete proof of the log-sum estimate for the square.
The second difference of x² log x telescopes in both directions. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Colors
open Real Set Energy
variable {s x : ℝ}

def primitive (x : ℝ) := x^2*log x
def slope (x : ℝ) := 2*x*log x+x
def err (s : ℝ) := primitive (1+s)+primitive (1-s)-3*s^2+0.23*s^4
def grad (s : ℝ) := slope (1+s)-slope (1-s)-6*s+0.92*s^3

theorem primitive_deriv (h : 0 < x) : HasDerivAt primitive (slope x) x := by
  convert ((hasDerivAt_id' x).fun_pow 2).mul (hasDerivAt_log h.ne') using 1
  · rfl
  norm_num [slope]
  field_simp

theorem slope_deriv (h : 0 < x) : HasDerivAt slope (2*log x+3) x := by
  have hi := hasDerivAt_id' x
  convert ((hi.const_mul 2).mul (hasDerivAt_log h.ne')).add hi using 1
  · rfl
  field_simp
  ring

theorem err_deriv (h : s ∈ Icc (0:ℝ) 0.5) : HasDerivAt err (grad s) s := by
  have hi := hasDerivAt_id' s
  have hp := (primitive_deriv (show 0 < 1+s by linarith [h.1])).scomp s (hi.const_add 1)
  have hm := (primitive_deriv (show 0 < 1-s by linarith [h.2])).scomp s (hi.const_sub 1)
  convert (((hp.add hm).sub ((hi.fun_pow 2).const_mul 3)).add
    ((hi.fun_pow 4).const_mul 0.23)) using 1
  · rfl
  norm_num [grad]
  ring

theorem grad_deriv (h : s ∈ Icc (0:ℝ) 0.5) :
    HasDerivAt grad (2*log (1-s^2)+2.76*s^2) s := by
  have hi := hasDerivAt_id' s
  have a : 0 < 1+s := by linarith [h.1]
  have b : 0 < 1-s := by linarith [h.2]
  have hp := (slope_deriv a).scomp s (hi.const_add 1)
  have hm := (slope_deriv b).scomp s (hi.const_sub 1)
  convert (((hp.sub hm).sub (hi.const_mul 6)).add
    ((hi.fun_pow 3).const_mul 0.92)) using 1
  · rfl
  rw [show 1-s^2 = (1+s)*(1-s) by ring,log_mul a.ne' b.ne']
  norm_num
  ring

theorem from_zero {f g : ℝ → ℝ} (d : ∀ s ∈ Icc (0:ℝ) 0.5, HasDerivAt f (g s) s)
    (he : f 0 = 0) (hp : ∀ s ∈ Icc (0:ℝ) 0.5, 0 ≤ g s) :
    ∀ x ∈ Icc (0:ℝ) 0.5, 0 ≤ f x := by
  have hm : MonotoneOn f (Icc (0:ℝ) 0.5) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun _ ht => (d _ ht).continuousAt.continuousWithinAt
    · exact fun _ ht => (d _ (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(d _ (interior_subset hy)).deriv]
      exact hp _ (interior_subset hy)
  exact fun _ ht => he.ge.trans (hm (left_mem_Icc.mpr (by norm_num)) ht ht.1)

theorem err_nonneg : ∀ x ∈ Icc (0:ℝ) 0.5, 0 ≤ err x := by
  apply from_zero (fun _ h => err_deriv h) (by simp [err,primitive])
  apply from_zero (fun _ h => grad_deriv h) (by simp [grad,slope])
  intro z hz
  have hq : z^2 ≤ 0.25 := by nlinarith [hz.1,hz.2]
  have hh : 0 < 1-z^2 := by linarith
  have he : 0 ≤ 2*(1-(1-z^2)⁻¹)+2.76*z^2 := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hq (sq_nonneg z)]
  linarith [one_sub_inv_le_log_of_pos hh]


theorem center (l : ℕ) :
    let x := (l:ℝ)+1
    2*log x ≤ primitive (x+1)-2*primitive x+primitive (x-1)-3+0.23/x^2 := by
  by_cases he : l = 0
  · subst l
    norm_num [primitive]
    linarith [log_two.1]
  let y := (l:ℝ)+1
  change 2*log y ≤ primitive (y+1)-2*primitive y+primitive (y-1)-3+0.23/y^2
  have hy : 2 ≤ y := by
    have hl : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
    unfold y; linarith
  have hp : 0 < y := by linarith
  have hu := err_nonneg (1/y) ⟨by positivity,by rw [div_le_iff₀ hp]; linarith⟩
  unfold err primitive at hu
  rw [show 1+1/y = (y+1)/y by field_simp,
    show 1-1/y = (y-1)/y by field_simp,log_div (by linarith) hp.ne',
    log_div (by linarith) hp.ne'] at hu
  unfold primitive
  field_simp at hu ⊢
  linarith only [hu]


end OrdinaryLieb.Colors
