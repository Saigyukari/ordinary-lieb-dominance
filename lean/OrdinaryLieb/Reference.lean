module
public import OrdinaryLieb.LogRational

/-! A rational certificate for a whole range of scales. Two inequalities
control the height and order parameters independently. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Tilt
open Envelope Envelope.Profile Set Real LogBound
variable {p : Profile} {n h w : ℕ} {a b z H K N M v t X A U k s : ℝ}

def H₀ (p : Profile) := p.h₀^2

def Reference (p : Profile) (A U k : ℝ) : Prop :=
  ∃ N X : ℝ, 0 < N ∧ 0 < X ∧ A ≤ X^2 ∧ U*N^2 ≤ X^2 ∧
    ∀ n h t, Scale p n h (H₀ p) N t →
      Sample n (t*X) ∧ F n (p.trial h n) (t*X) ≤ k*(t*X)^2

theorem zero_area (a : Valid p) : 0 < H₀ p :=
  sq_pos_of_pos (by linarith [a.h₀])

theorem area_lower (a : Instance p n h) : H₀ p ≤ (h:ℝ)^2 :=
  pow_le_pow_left₀ (by linarith [a.good.valid.h₀]) a.height _

theorem Reference.bound (r : Reference p A U k) (d : Instance p n h)
    (hs : 0 < s) (ha : s^2*H₀ p^2 ≤ A*((h:ℝ)^2)^2) (hu : s^2 ≤ U*(n:ℝ)^2) :
    Sample n s ∧ F n (p.trial h n) s ≤ k*s^2 := by
  obtain ⟨N,X,hn,hx,hA,hU,e⟩ := r
  have hH := zero_area d.good.valid
  have he : Scale p n h (H₀ p) N (s/X) := by
    refine ⟨d,hH,area_lower d,div_pos hs hx,?_,?_⟩
    · rw [div_mul_eq_mul_div,div_le_iff₀ hx]
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,mul_pow,mul_comm _ (X^2)]
      exact ha.trans (mul_le_mul_of_nonneg_right hA (sq_nonneg _))
    · rw [div_mul_eq_mul_div,div_le_iff₀ hx]
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,mul_pow]
      linarith only [mul_le_mul_of_nonneg_right hU (sq_nonneg (n:ℝ)),
        mul_le_mul_of_nonneg_right hu (sq_nonneg N)]
  specialize e n h _ he
  rw [div_mul_cancel₀ _ hx.ne'] at e
  exact e

def startCurve (p : Profile) (K N : ℝ) := curve p.a p.b (H₀ p) K N
def endCurve (p : Profile) (K N : ℝ) := curve p.A p.B (H₀ p) K N
def joinPoint (p : Profile) (K : ℝ) := H₀ p*p.u-K

theorem at_join (d : Valid p) (K N : ℝ) :
    let c := startCurve p K N
    let f := endCurve p K N
    let v := joinPoint p K
    c.X v = f.X v ∧ c.base v = f.base v := by
  have hn := zero_area d
  have he : (startCurve p K N).g (joinPoint p K) = (endCurve p K N).g (joinPoint p K) := by
    rw [startCurve,endCurve,curve_g,curve_g,correction,correction,joinPoint]
    rw [add_sub_cancel,mul_div_cancel_left₀ _ hn.ne']
    unfold Profile.A D
    ring
  dsimp only
  unfold Curve.base Curve.r Curve.X
  rw [he]
  exact ⟨rfl,rfl⟩

def baseUp (c : Curve) (v : ℝ) :=
  v*(1-low (c.r v))+c.N*LogBound.up (1-c.X v/c.N)

def contribution (c : Curve) (L M : ℝ) := (M-L)*LogBound.up (c.average L M)

theorem baseBound {c : Curve} (d : c.Good M) : c.base M ≤ baseUp c M :=
  add_le_add (mul_le_mul_of_nonneg_left
    (sub_le_sub le_rfl (low_log (d.r_pos ⟨d.endpt,le_rfl⟩))) d.endpt)
    (mul_le_mul_of_nonneg_left (log_up (d.remain ⟨d.endpt,le_rfl⟩)) d.N.le)

theorem Piece.cost (u : Piece p a b H K N M) (d : Scale p n h H N t)
    (hl : v ∈ Icc 0 M) (ha : 0 < (curve a b H K N).average v M) :
    let c := curve a b H K N
    F n (p.trial h n) (t*c.X M) - F n (p.trial h n) (t*c.X v) ≤
    t^2 * (c.base M-c.base v+contribution c v M) :=
  (u.increment d hl ha).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (log_up ha) (sub_nonneg.mpr hl.2)))
    (sq_nonneg _))

theorem Piece.start (u : Piece p a b H K N M) (d : Scale p n h H N t)
    (ha : 0 < (curve a b H K N).average 0 M) :
    let c := curve a b H K N
    F n (p.trial h n) (t*c.X M) ≤ t^2*(c.base M+contribution c 0 M) := by
  simpa only [Curve.X_zero,mul_zero,d.law.F_zero,sub_zero,Curve.base_zero] using
    u.cost d ⟨le_rfl,u.endpt⟩ ha

end OrdinaryLieb.Tilt
