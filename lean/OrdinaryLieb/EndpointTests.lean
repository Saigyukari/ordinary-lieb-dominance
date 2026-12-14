module
public import OrdinaryLieb.PolynomialBounds

/-! Quadratic tests covering the minimum ratio, its cap, the initial
exchange slope, and the two terminal checks for exterior feedback. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Envelope.Profile
open Bounds
variable {p : Profile} {z x : ℝ}

def startTest (p : Profile) (r : ℝ) : Prop :=
  0 ≤ r ∧ r^2 ≤ p.a ∧ quad (r+1/p.t) (2*r-2-p.t) r p.z₀ p.z₁

def lateTest (p : Profile) : Prop :=
  quad (p.γ*p.u*p.D+1) (2*p.γ*p.u*p.D-p.u-p.k) (p.γ*p.u*p.D-p.u^2) p.z₀ p.z₁ ∧
  right (p.γ*(3*p.A+6*p.B)-1) (p.γ*(3*p.A+4*p.B)-(3+p.k)) (p.γ*(p.A+p.B)-1) 0

def piece (p : Profile) (a b : ℝ) : Prop :=
  right (b*(1+p.z₀)^2) (a*(1+p.z₀)-1) 0.22 0 ∧
  right (2.12*(1+p.z₀)*(b*(1+p.z₀)^2)) (2.12*(1+p.z₀)*(a*(1+p.z₀)-1))
    (2.12*(1+p.z₀)-p.cap) 0.497

def trialTest (p : Profile) : Prop :=
  p.slope ≤ 0.014*p.h₀^2 ∧ p.piece p.a p.b ∧ p.piece p.A p.B

theorem startTest.bound {r : ℝ} (ht : startTest p r) (a : Valid p)
    (hl : p.z₀ ≤ z) (hr : z ≤ p.z₁) : p.L z ^2 ≤ p.a*(1+z)^4 := by
  have he := ht.2.2.nonneg hl hr
  have hf : p.L z ≤ r*(1+z)^2 := by
    unfold L
    simp only [div_eq_mul_inv] at he ⊢
    linarith only [he]
  have hz := a.z₀.trans hl
  have hg := (show 0 ≤ z*(1+z) by positivity).trans (a.L_lower hz (hr.trans a.z₁))
  linarith only [pow_le_pow_left₀ hg hf 2,
    mul_le_mul_of_nonneg_right ht.2.1 (show 0 ≤ (1+z)^4 by positivity)]

theorem lateTest.prove (ht : lateTest p) (a : Valid p) (hl : p.z₀ ≤ z) (hr : z ≤ p.z₁) :
    Late p z := by
  have hz := a.z₀.trans hl
  have hγ : 0 ≤ p.γ := by
    unfold γ
    have he : 0 < p.h₀ := by linarith [a.h₀]
    rw [sub_nonneg,div_le_one (by positivity)]
    nlinarith [a.h₀]
  constructor
  · linarith only [ht.1.nonneg hl hr]
  have ha := a.a.le.trans a.A_ge
  have hb := a.B
  linarith only [ht.2.nonneg hz,
    show 0 ≤ p.γ*((p.A+4*p.B)*z^3+p.B*z^4) by positivity]

theorem trialTest.prove (ht : trialTest p) (a : Valid p) : Trial p := by
  refine ⟨ht.1,?_,?_⟩
  · intro x hx
    rcases le_total ((1+p.z₀)*x) p.u with he | he
    · rw [a.P_early he]
      linarith only [ht.2.1.1.nonneg hx]
    rw [a.P_late he]
    linarith only [ht.2.2.1.nonneg hx]
  intro x hx
  rcases le_total ((1+p.z₀)*x) p.u with he | he
  · rw [a.P_early he]
    linarith only [ht.2.1.2.nonneg hx]
  rw [a.P_late he]
  linarith only [ht.2.2.2.nonneg hx]

end OrdinaryLieb.Envelope.Profile
