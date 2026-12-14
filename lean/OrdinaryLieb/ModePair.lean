module
public import OrdinaryLieb.NormalModes

/-! The quadratic occupation inequality for arbitrary spectator polynomials. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Gauss
open Real MeasureTheory Finset ComplexConjugate Fock Polynomial Filter

def surplus (A B T : ℝ) := (5*(A*B)-4*(A+B)+3)*T

theorem mode_surplus {m : ℝ} (hm : 0 ≤ m) (hu : m ≤ 1) (f : Polynomial Poly) :
    0 ≤ ∫ w, surplus (‖(√(P m):ℂ)*w.1+(√(Q m):ℂ)*w.2‖^2)
      (‖(√(P m):ℂ)*w.1-(√(Q m):ℂ)*w.2‖^2) (‖bi f w‖^2) ∂pair := by
  have hp : 0 ≤ P m := by unfold P; linarith
  have hq : 0 ≤ Q m := by unfold Q; linarith
  have h0 (w : ℂ × ℂ) :
      surplus (‖(√(P m):ℂ)*w.1+(√(Q m):ℂ)*w.2‖^2)
        (‖(√(P m):ℂ)*w.1-(√(Q m):ℂ)*w.2‖^2) (‖bi f w‖^2) =
      5*‖((P m:ℂ)*w.1^2-(Q m:ℂ)*w.2^2)*bi f w‖^2 -
      8*(P m*‖w.1*bi f w‖^2 + Q m*‖w.2*bi f w‖^2) +3*‖bi f w‖^2 := by
    let u := (√(P m):ℂ)*w.1
    let v := (√(Q m):ℂ)*w.2
    have ha : ‖u+v‖^2+‖u-v‖^2 = 2*(P m*‖w.1‖^2+Q m*‖w.2‖^2) := by
      rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_add,Complex.normSq_sub,
        Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
      simp only [u,v,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),
        sq_sqrt hp,sq_sqrt hq]
      ring
    have hb : ‖u+v‖^2*‖u-v‖^2 = ‖(P m:ℂ)*w.1^2-(Q m:ℂ)*w.2^2‖^2 := by
      rw [← mul_pow,← norm_mul,← sq_sub_sq]
      unfold u v
      rw [mul_pow,mul_pow,← Complex.ofReal_pow,← Complex.ofReal_pow,sq_sqrt hp,sq_sqrt hq]
    change surplus (‖u+v‖^2) (‖u-v‖^2) _ = _
    rw [surplus,ha,hb,norm_mul,norm_mul,norm_mul,mul_pow,mul_pow,mul_pow]
    ring
  have hF : Moments pair (bi f) := by rw [bi_wave];exact wave_ok _ _ _
  have h1 : Moments pair (fun w => w.1) := scalar.fst
  have h2 : Moments pair (fun w => w.2) := scalar.snd
  have h3 := (((h1.pow 2).cmul (P m:ℂ)).sub ((h2.pow 2).cmul (Q m:ℂ))).mul hF
  have h4 := (((h1.mul hF).norm.pow 2).cmul (P m)).add (((h2.mul hF).norm.pow 2).cmul (Q m))
  simp_rw [h0]
  rw [integral_add (((h3.norm.pow 2).cmul 5).sub (h4.cmul 8)).int ((hF.norm.pow 2).cmul 3).int,
    integral_sub ((h3.norm.pow 2).cmul 5).int (h4.cmul 8).int,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_add (((h1.mul hF).norm.pow 2).cmul (P m)).int
      (((h2.mul hF).norm.pow 2).cmul (Q m)).int,integral_const_mul,integral_const_mul]
  exact two_modes hm hu _

variable {ι κ : Type*} [Fintype ι] {a b : ι → ℂ}

def fresh (u v g : ι → ℂ) (w : ℂ × ℂ) := refresh v (refresh u g w.1) w.2

theorem fresh_law {p q : ℝ} (ha : energy a = 4*p) (hb : energy b = 4*q) :
    MeasurePreserving (fun w => fresh (unitize a p) (unitize b q) w.1 w.2)
      ((law ι).prod pair) (law ι) :=
  (unitize_law hb).comp (((unitize_law ha).prod (MeasurePreserving.id γ)).comp
    (measurePreserving_prodAssoc (law ι) γ γ).symm)

def encoded (u v g t : ι → ℂ) : Polynomial Poly :=
  C (C (lin t g-lin u g*corr t u-(lin v g-lin u g*corr v u)*corr t v) +
    C (corr t v)*X) + C (C (corr t u-corr v u*corr t v))*X

theorem bi_encoded (u v g t : ι → ℂ) (w : ℂ × ℂ) :
    bi (encoded u v g t) w = lin t (fresh u v g w) := by
  simp [bi,encoded,fresh,lin_refresh]
  ring

theorem spectator (u v g : ι → ℂ) (z : κ → ι → ℂ) (s : Finset κ) (w : ℂ × ℂ) :
    block z 1 s (fresh u v g w) = ‖bi (∏ i ∈ s, encoded u v g (z i)) w‖^2 := by
  have h : bi (∏ i ∈ s, encoded u v g (z i)) w =
      ∏ i ∈ s, bi (encoded u v g (z i)) w := by simp only [bi,eval_prod]
  rw [h,norm_prod,← prod_pow]
  simp [bi_encoded,block,factor]

end OrdinaryLieb.Gauss
