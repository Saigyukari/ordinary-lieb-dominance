module
public import OrdinaryLieb.Resolvent

/-! The two by two variational bound. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Radial
open MeasureTheory Filter

def bracket (w : ℝ → ℝ) (t : ℝ) := ∫ x, w x * invPower 1 x / (t+x) ∂ν

def N (a b c t : ℝ) :=
  a^2 * (b + (t-1/4)*c) - 2*a*b*(a+(t-1/4)*b) + b^2*(1+(t-1/4)*a)
def M (a b c t : ℝ) :=
  (1+(t-1/4)*a)*(b+(t-1/4)*c) - (a+(t-1/4)*b)^2

structure Moments (w : ℝ → ℝ) (a b c : ℝ) : Prop where
  pos : ∀ x : ℝ, 0 < x → 0 ≤ w x
  h₀ : Mean w 1
  h₁ : Mean (fun x => w x*invPower 1 x) a
  h₂ : Mean (fun x => w x*invPower 2 x) b
  h₃ : Mean (fun x => w x*invPower 3 x) c

theorem m_left : Moments (fun _ => 1) e f j :=
  ⟨fun _ _ => zero_le_one,mean_one,by simpa using mean_inv1,
    by simpa using mean_inv2,by simpa using mean_inv3⟩

def u := 1-e/4
def v := e-f/4
def r := f-j/4

theorem m_right : Moments (fun x => x) u v r := by
  refine ⟨fun _ h => h.le,mean_X,?_,?_,?_⟩
  · unfold u
    rw [div_eq_inv_mul]
    apply (mean_one.sub (mean_inv1.mul 4⁻¹)).congr
    intro x hx
    unfold invPower
    field_simp
    ring
  · unfold v
    rw [div_eq_inv_mul]
    apply (mean_inv1.sub (mean_inv2.mul 4⁻¹)).congr
    intro x hx
    unfold invPower
    field_simp
    ring
  · unfold r
    rw [div_eq_inv_mul]
    apply (mean_inv2.sub (mean_inv3.mul 4⁻¹)).congr
    intro x hx
    unfold invPower
    field_simp
    ring

variable {w : ℝ → ℝ} {a b c t : ℝ}

theorem Moments.bracket_ok (h : Moments w a b c) (ht : 0<t) :
    Mean (fun x => w x*invPower 1 x/(t+x)) (bracket w t) := by
  refine ⟨(h.h₁.ok.div_const t).mono' ?_ ?_, rfl⟩
  · exact (h.h₁.ok.aemeasurable.div (by fun_prop : AEMeasurable (fun x => t+x) ν)).aestronglyMeasurable
  filter_upwards [pos_ae] with x hx
  have := h.pos x hx
  unfold invPower
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  linarith

theorem point_test {x t w : ℝ} (ht : 0 < t) (hx : 0 < x) (hw : 0 ≤ w) (α β : ℝ) :
    (2*α*(w*invPower 1 x)+2*β*(w*invPower 2 x)) -
    (α^2 * (w + (t-1/4)*(w*invPower 1 x)) +
      (2*α*β) * (w*invPower 1 x + (t-1/4)*(w*invPower 2 x)) +
      β^2 * (w*invPower 2 x + (t-1/4)*(w*invPower 3 x))) ≤
    w*invPower 1 x/(t+x) := by
  apply sub_nonneg.mp
  convert mul_nonneg (show 0 ≤ w*invPower 1 x/(t+x) by unfold invPower; positivity)
    (sq_nonneg (1-(t+x)*(α+β*invPower 1 x))) using 1
  unfold invPower
  field_simp
  ring

theorem Moments.variational (h : Moments w a b c) (ht : 0 < t) (α β : ℝ) :
    (2*α*a+2*β*b) - (α^2*(1+(t-1/4)*a) + 2*α*β*(a+(t-1/4)*b) +
      β^2*(b+(t-1/4)*c)) ≤ bracket w t := by
  have h1 := (h.h₁.mul (2*α)).add (h.h₂.mul (2*β))
  have h2 := (h.h₀.add (h.h₁.mul (t-1/4))).mul (α^2)
  have h3 := (h.h₁.add (h.h₂.mul (t-1/4))).mul (2*α*β)
  have h4 := (h.h₂.add (h.h₃.mul (t-1/4))).mul (β^2)
  exact (h1.sub ((h2.add h3).add h4)).le (h.bracket_ok ht)
    (fun x hx => point_test ht hx (h.pos _ hx) _ _)

theorem optimal (a b c d e : ℝ) (he : 0 < c*e-d^2) :
    let α := (e*a - d*b)/(c*e-d^2)
    let β := (c*b - d*a)/(c*e-d^2)
    (a^2*e-2*a*b*d+b^2*c)/(c*e-d^2) = 2*α*a+2*β*b - (α^2*c+2*α*β*d+β^2*e) := by
  dsimp only
  generalize hy : c*e-d^2 = y at he ⊢
  field_simp
  rw [← hy]
  ring

theorem Moments.lower (h : Moments w a b c) (ht : 0 < t) (hm : 0 < M a b c t) :
    N a b c t / M a b c t ≤ bracket w t := by
  change 0 < (1+(t-1/4)*a)*(b+(t-1/4)*c)-(a+(t-1/4)*b)^2 at hm
  unfold N M
  rw [optimal _ _ _ _ _ hm]
  exact h.variational ht _ _

theorem A_shift {t : ℝ} (ht : 0 < t) : A t = e + (1/4-t)*bracket (fun _ => 1) t := by
  symm
  apply ((mean_inv1.add ((m_left.bracket_ok ht).mul (1/4-t))).congr
    (v := fun x => 1/(t+x)) ?_).eq.symm
  intro x hx
  unfold invPower
  field_simp
  ring

theorem A_shift' {t : ℝ} (ht : 0 < t) :
    t*A t = e/4+(t-1/4)*bracket (fun x => x) t := by
  apply (mean_A ht |>.mul t).eq.symm.trans
  rw [div_eq_inv_mul]
  apply (((mean_inv1.mul 4⁻¹).add ((m_right.bracket_ok ht).mul (t-1/4))).congr
    (v := fun x => t*(1/(t+x))) ?_).eq
  intro x hx
  unfold invPower
  field_simp
  ring

end OrdinaryLieb.Radial
