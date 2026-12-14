module
public import OrdinaryLieb.PhaseTest

/-! Tilted logarithm for one pair of complex modes. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Gauss
open MeasureTheory Real Finset Filter
open Radial (Valid gain reward)

def Δ (y z x : ℝ) :=
  log (1+z) + reward (1/(1+z)) (y/(1+z)) x

def defect (y z x : ℝ) (w : ℂ × ℂ) :=
  log (y+‖w.1+(√z:ℂ)*w.2‖^2)-log (x+‖w.1‖^2)-Δ y z x

def splitGap (p b x : ℝ) (w : ℂ × ℂ) :=
  log (b+‖mix p w‖^2)-log (x+‖w.1‖^2)-reward p b x

variable {y z x p b : ℝ}

theorem shifted (hz : 0 ≤ z) (w : ℂ × ℂ) :
    (√(1+z):ℂ) * mix (1/(1+z)) w = w.1+(√z:ℂ)*w.2 := by
  have h1 : √(1+z)*√(1/(1+z)) = 1 := by
    rw [← sqrt_mul (by positivity),mul_one_div,div_self (by positivity),sqrt_one]
  have h2 : √(1+z)*√(1-1/(1+z)) = √z := by
    rw [← sqrt_mul (by positivity),mul_sub,mul_one,mul_one_div,div_self (by positivity)]
    ring_nf
  unfold mix
  rw [mul_add, ← mul_assoc,← mul_assoc (√(1+z):ℂ),← Complex.ofReal_mul,h1,
    ← Complex.ofReal_mul,h2,Complex.ofReal_one,one_mul]

theorem defect_eq (hy : 0 ≤ y) (hz : 0 ≤ z) (x : ℝ) :
    defect y z x =ᵐ[pair] splitGap (1/(1+z)) (y/(1+z)) x := by
  have h1 := mix_gamma (by positivity : 0 ≤ 1/(1+z)) (div_le_self zero_le_one (by linarith))
  filter_upwards [h1.quasiMeasurePreserving.ae (scaled_log (by positivity : 0<1+z) hy)] with w hw
  dsimp only [splitGap,defect,Δ]
  rw [shifted hz] at hw
  rw [hw]
  ring

theorem splitGap_ok (hp : 0 ≤ p) (hu : p ≤ 1) (hb : 0 ≤ b) (hx : 0 ≤ x) :
    MemLp (splitGap p b x) 2 pair :=
  (((log_gamma hb).comp_measurePreserving (mix_gamma hp hu)).sub
    ((log_gamma hx).comp_measurePreserving measurePreserving_fst)).sub (memLp_const _)

theorem defect_ok (h : Valid y z x) : MemLp (defect y z x) 2 pair := by
  have := h.nz
  have hy := h.ny
  rw [memLp_congr_ae (defect_eq hy h.nz x)]
  exact splitGap_ok (by positivity) (div_le_self zero_le_one (by linarith))
    (by positivity) h.px.le

theorem defect_rot (y z x : ℝ) : Circular pair Prod.fst (defect y z x) := by
  intro c hc
  refine ⟨_,(phase_law hc).prod (phase_law hc),fun _ => rfl,?_⟩
  intro w
  dsimp only [defect,Prod.map]
  rw [show c*w.1 + (√z:ℂ)*(c*w.2) = c*(w.1+(√z:ℂ)*w.2) by ring,
    norm_mul,norm_mul,hc,one_mul,one_mul]

theorem splitGap_mean (hp : 0 ≤ p) (hu : p ≤ 1) (hb : 0 ≤ b) (hx : 0 ≤ x) (k : ℕ) :
    (∫ w, (‖w.1‖^2)^k * splitGap p b x w ∂pair) =
      k.factorial * (gain p b x k - reward p b x) := by
  have hi := (scalar.fst (ν:=γ) |>.norm.pow 2).pow k
  have h1 := hi.times ((log_gamma hb).comp_measurePreserving (mix_gamma hp hu))
  have h2 := hi.times ((log_gamma hx).comp_measurePreserving measurePreserving_fst)
  have h3 := hi.int.mul_const (reward p b x)
  dsimp only [Function.comp_apply] at h1 h2
  simp_rw [splitGap, mul_sub]
  have hh := h1.sub h2
  rw [Pi.sub_def] at hh
  rw [integral_sub hh h3,integral_sub h1 h2,integral_mul_const,
    thinned_log k hp hu hb]
  have h4 := integral_fun_fst (μ:=γ) (ν:=γ) (fun z => (‖z‖^2)^k * log (x+‖z‖^2))
  have h5 := integral_fun_fst (μ:=γ) (ν:=γ) (fun z => (‖z‖^2)^k)
  rw [log_gamma_mean k hx,probReal_univ,one_smul] at h4
  rw [power_mean,probReal_univ,one_smul] at h5
  rw [h4,h5,Radial.gain]
  ring

theorem defect_mean (h : Valid y z x) (k : ℕ) :
    (∫ w, (‖w.1‖^2)^k * defect y z x w ∂pair) = k.factorial *
      (gain (1/(1+z)) (y/(1+z)) x k - reward (1/(1+z)) (y/(1+z)) x) := by
  have := h.nz
  have hy := h.ny
  rw [← splitGap_mean (by positivity) (div_le_self zero_le_one (by linarith))
    (by positivity) h.px.le]
  exact integral_congr_ae (EventuallyEq.mul EventuallyEq.rfl (defect_eq hy h.nz x))

theorem defect_test (h : Valid y z x) :
    PhaseTest pair Prod.fst (fun w => (x+‖w.1‖^2)*defect y z x w) := by
  have hw := Weight.of_two (defect_ok h)
  have hs := scalar.fst (ν:=γ) |>.norm.pow 2
  refine ⟨scalar.fst,hw.mul ((Moments.const _).add hs),
    (defect_rot _ _ _).mul (f:=fun t => x+t),?_⟩
  intro k
  have hh (w : ℂ × ℂ) : (‖w.1‖^2)^k*((x+‖w.1‖^2)*defect y z x w) =
      x*((‖w.1‖^2)^k*defect y z x w)+(‖w.1‖^2)^(k+1)*defect y z x w := by ring
  simp_rw [hh]
  rw [integral_add ((hw.int (hs.pow k)).const_mul x) (hw.int (hs.pow (k+1))),
    integral_const_mul,defect_mean h,defect_mean h,Nat.factorial_succ]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (h.reward_bound k) (Nat.cast_nonneg (α:=ℝ) k.factorial)]

end OrdinaryLieb.Gauss
