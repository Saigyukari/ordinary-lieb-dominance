module
public import OrdinaryLieb.Comparison

/-! Low-degree certificates for the scalar comparison. Quadratics use
vertex or endpoint tests. A quartic uses the Bernstein basis on a
closed interval. All tests are exact inequalities between rationals. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Bounds

def right (a b c l : ℝ) : Prop :=
  (0 < a ∧ b^2 ≤ 4*a*c) ∨
  (0 ≤ a ∧ 0 ≤ 2*a*l+b ∧ 0 ≤ a*l^2+b*l+c)

def quad (a b c l r : ℝ) : Prop :=
  right a b c l ∨ (0 ≤ a ∧ 2*a*r+b ≤ 0 ∧ 0 ≤ a*r^2+b*r+c)

theorem right.nonneg {a b c l x : ℝ} (h : right a b c l) (hx : l ≤ x) :
    0 ≤ a*x^2+b*x+c := by
  rcases h with ⟨ha,hb⟩ | ⟨ha,hb,hc⟩
  · apply nonneg_of_mul_nonneg_right _ ha
    linarith only [sq_nonneg (2*a*x+b),hb]
  linarith only [hc,mul_nonneg hb (sub_nonneg.mpr hx),mul_nonneg ha (sq_nonneg (x-l))]

theorem quad.nonneg {a b c l r x : ℝ} (h : quad a b c l r) (hl : l ≤ x) (hr : x ≤ r) :
    0 ≤ a*x^2+b*x+c := by
  rcases h with h | ⟨ha,hb,hc⟩
  · exact h.nonneg hl
  linarith only [hc,mul_nonpos_of_nonpos_of_nonneg hb (sub_nonneg.mpr hr),
    mul_nonneg ha (sq_nonneg (x-r))]

def bernstein (h a b c d e : ℝ) : Prop :=
  0 < h ∧ 0 ≤ a ∧ 0 ≤ 4*a+h*b ∧ 0 ≤ 6*a+3*h*b+h^2*c ∧
  0 ≤ 4*a+3*h*b+2*h^2*c+h^3*d ∧ 0 ≤ a+h*b+h^2*c+h^3*d+h^4*e

theorem bernstein.nonneg {h a b c d e x : ℝ} (hc : bernstein h a b c d e)
    (hl : 0 ≤ x) (hu : x ≤ h) : 0 ≤ a+b*x+c*x^2+d*x^3+e*x^4 := by
  obtain ⟨hp,ha,hb,hc,hd,he⟩ := hc
  have hv := sub_nonneg.mpr hu
  apply nonneg_of_mul_nonneg_right _ (pow_pos hp 4)
  rw [show h^4*(a+b*x+c*x^2+d*x^3+e*x^4) =
      a*(h-x)^4+(4*a+h*b)*x*(h-x)^3+(6*a+3*h*b+h^2*c)*x^2*(h-x)^2+
      (4*a+3*h*b+2*h^2*c+h^3*d)*x^3*(h-x)+(a+h*b+h^2*c+h^3*d+h^4*e)*x^4 by ring]
  positivity

end OrdinaryLieb.Bounds
