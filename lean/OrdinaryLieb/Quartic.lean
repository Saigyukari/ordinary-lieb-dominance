module
public import OrdinaryLieb.EndpointTests

/-! A uniform positivity check for the initial regime at the join. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Envelope.Profile
open Bounds
variable {p : Profile} {z l r F : ℝ}

def T (p : Profile) (F z : ℝ) :=
  let q := 1+z-p.u
  p.D*(1+z)*q^3 - (p.L z+p.u*(1-p.u))^2 -
    p.u*(q^2+p.rho (1+p.z₀-p.u)+F*(p.C^2-2*q)^2)

def T1 (p : Profile) (F l : ℝ) :=
  let q := 1+l-p.u
  p.D*(q^3+3*(1+l)*q^2) - 2*(p.L l+p.u*(1-p.u))*(2+p.t-2*l/p.t) -
    p.u*(2*q-4*F*(p.C^2-2*q))

def T2 (p : Profile) (F l : ℝ) :=
  let q := 1+l-p.u
  p.D*(3*q^2+3*(1+l)*q) - (2+p.t-2*l/p.t)^2 + 2*(p.L l+p.u*(1-p.u))/p.t -
    p.u*(1+4*F)

def T3 (p : Profile) (l : ℝ) := p.D*(1+l+3*(1+l-p.u)) + 2*(2+p.t-2*l/p.t)/p.t
def T4 (p : Profile) := p.D-1/p.t^2

theorem T_expand (p : Profile) (F l v : ℝ) :
    p.T F (l+v) = p.T F l+p.T1 F l*v+p.T2 F l*v^2+p.T3 l*v^3+p.T4*v^4 := by
  unfold T T1 T2 T3 T4 L
  ring

def test (p : Profile) (F l r : ℝ) : Prop :=
  bernstein (r-l) (p.T F l) (p.T1 F l) (p.T2 F l) (p.T3 l) p.T4

def stopTest (p : Profile) (F : ℝ) : Prop :=
  ((F = 0 ∧ p.C^2 ≤ 2*(1+p.z₀-p.u)) ∨ F = p.f^2/4) ∧
  (p.test F p.z₀ p.z₁ ∨
    (p.test F p.z₀ (0.4*p.z₁) ∧ p.test F (0.4*p.z₁) p.z₁))

theorem test.prove (ht : test p F l r) (hl : l ≤ z) (hr : z ≤ r) : 0 ≤ p.T F z := by
  have hx := bernstein.nonneg ht (sub_nonneg.mpr hl) (sub_le_sub hr le_rfl)
  rw [← T_expand,add_sub_cancel] at hx
  exact hx

theorem stopTest.T_pos (ht : stopTest p F) (hl : p.z₀ ≤ z) (hr : z ≤ p.z₁) :
    0 ≤ p.T F z := by
  rcases ht.2 with h | ⟨h₁,h₂⟩
  · exact h.prove hl hr
  rcases le_total z (0.4*p.z₁) with hv | hv
  · exact h₁.prove hl hv
  exact h₂.prove hv hr

theorem stopTest.bound (ht : stopTest p F) (a : Valid p) (hl : p.z₀ ≤ z) (hr : z ≤ p.z₁) :
    p.U z p.u ^2+p.u*p.overhead (1+z-p.u) ≤ (1+z)*(1+z-p.u)*p.D := by
  have hr₁ : p.rho (1+z-p.u) ≤ p.rho (1+p.z₀-p.u) := by
    unfold rho
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) (by positivity)
  have hb : p.beta (1+z-p.u)^2/4 ≤ F*(p.C^2-2*(1+z-p.u))^2 := by
    unfold beta
    rcases ht.1 with ⟨h₀,h₁⟩ | h₂
    · rw [max_eq_left (by linarith : p.C^2-2*(1+z-p.u) ≤ 0),h₀]
      simp
    rw [h₂]
    rcases le_total 0 (p.C^2-2*(1+z-p.u)) with h | h
    · rw [max_eq_right h]; exact le_of_eq (by ring)
    rw [max_eq_left h,mul_zero,zero_pow (by decide : 2≠0),zero_div]
    positivity
  have hq : 0 < 1+z-p.u := by linarith [a.z₀,a.u_cap]
  have he := ht.T_pos hl hr
  unfold T at he
  unfold U overhead
  field_simp
  linarith only [he,mul_le_mul_of_nonneg_left hr₁ a.u.le,mul_le_mul_of_nonneg_left hb a.u.le]

structure Checked (p : Profile) : Prop where
  valid : Valid p
  trial : Trial p
  early : ∀ z, p.z₀ ≤ z → z ≤ p.z₁ → Early p z
  late : ∀ z, p.z₀ ≤ z → z ≤ p.z₁ → Late p z

theorem check (a : Valid p) (h₁ : trialTest p) (h₂ : startTest p r) (h₃ : stopTest p F)
    (h₄ : lateTest p) : Checked p :=
  ⟨a,h₁.prove a,fun _ hl hr => ⟨h₂.bound a hl hr,h₃.bound a hl hr⟩,
    fun _ hl hr => h₄.prove a hl hr⟩

end OrdinaryLieb.Envelope.Profile
