module
public import LiebFurther.Thinning
public import LiebFurther.PrivateNoise

/-! On the subset lattice, every normalized character obeys the same
linear evolution as the permanent. All inactive coordinates are kept
as orthogonal spectators. This allows restriction without changing the
type of the underlying permutation group. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Noise
open Equiv Matrix Finset
open scoped ComplexOrder

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (Perm ι) V) {A : Matrix ι ι ℂ}

omit [Fintype ι] in
theorem dilute_corr (ha : Correlation A) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    Correlation (dilute v A) :=
  ⟨dilute_psd ha.psd hv hv',fun i => by simp [dilute,ha.unit]⟩

theorem dilute_word_keep (ha : Correlation A) (u : ℝ) (s : Finset ι) (g : Perm ι) :
    word (keep (dilute u A) s) g = ∑ t, (thin u s t:ℂ) * word (keep A t) g := by
  rw [keep_dilute,word_dilute]
  simp_rw [word_keep_corr ha]
  have e := congrArg Complex.ofReal (inclusion u s g.supportFinset)
  simp only [Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_zero,
    Complex.ofReal_pow] at e
  simp only [mul_ite,mul_zero]
  simp_rw [← ite_zero_mul,← sum_mul,e]

theorem evolve (ha : Correlation A) (f : Perm ι → ℂ) (u v : ℝ) (s : Finset ι)
    (hv : 0 ≤ v) (hv' : v ≤ 1) :
    (∑ g, f g * word (keep (dilute (u*v) A) s) g) =
    ∑ t, (thin u s t:ℂ) * ∑ g, f g * word (keep (dilute v A) t) g := by
  rw [← dilute_mul]
  simp only [dilute_word_keep (dilute_corr ha hv hv'),mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun g _ => mul_left_comm ..

def mass (A : Matrix ι ι ℂ) (v : ℝ) (s : Finset ι) :=
  (keep (dilute v A) s).permanent.re

def signal (A : Matrix ι ι ℂ) (v : ℝ) (s : Finset ι) :=
  (immanant ρ (keep (dilute v A) s)).re

def relative (A : Matrix ι ι ℂ) (v : ℝ) (s : Finset ι) :=
  signal ρ A v s / mass A v s

theorem mass_evolve (ha : Correlation A) (u v : ℝ) (s : Finset ι)
    (hv : 0 ≤ v) (hv' : v ≤ 1) :
    mass A (u*v) s = ∑ t, thin u s t * mass A v t := by
  have he := evolve ha (fun _ => 1) u v s hv hv'
  simpa [mass,permanent_eq_sum,Complex.re_sum] using congrArg Complex.re he

theorem signal_evolve (ha : Correlation A) (u v : ℝ) (s : Finset ι)
    (hv : 0 ≤ v) (hv' : v ≤ 1) :
    signal ρ A (u*v) s = ∑ t, thin u s t * signal ρ A v t := by
  simpa [signal,immanant,Complex.re_sum] using
    congrArg Complex.re (evolve ha (score ρ) u v s hv hv')

theorem mass_lower (ha : Correlation A) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) (s : Finset ι) :
    1 ≤ mass A v s := by
  have hc := keep_corr (dilute_corr ha hv hv') s
  have h := prod_diag_le_permanent hc.psd
  simp only [hc.unit,prod_const_one] at h
  exact Complex.re_le_re h

theorem mass_pos (ha : Correlation A) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) (s : Finset ι) :
    0 < mass A v s := zero_lt_one.trans_le (mass_lower ha hv hv' s)

theorem relative_bound [FiniteDimensional ℂ V] [Nontrivial V]
    (ha : Correlation A) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) (s : Finset ι) :
    relative ρ A v s ≤ 1 :=
  (div_le_one (mass_pos ha hv hv' s)).mpr
    (Complex.re_le_re (permanental_dominance ρ (keep_corr (dilute_corr ha hv hv') s).psd))

/-- A change of measure by the permanent. From attenuation u*v,
move to attenuation v and thin the retained set with parameter u. -/
def bridge (A : Matrix ι ι ℂ) (u v : ℝ) (s t : Finset ι) :=
  thin u s t * mass A v t / mass A (u*v) s

variable {u v w : ℝ}

theorem bridge_nonneg (ha : Correlation A)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) (s t : Finset ι) :
    0 ≤ bridge A u v s t :=
  div_nonneg (mul_nonneg (thin_nonneg hu hu' _ _) (mass_pos ha hv hv' t).le)
    (mass_pos ha (mul_nonneg hu hv) ((mul_le_of_le_one_left hv hu').trans hv') s).le

theorem bridge_total (ha : Correlation A)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) (s : Finset ι) :
    ∑ t, bridge A u v s t = 1 := by
  unfold bridge
  rw [← sum_div,← mass_evolve ha u v s hv hv',
    div_self (mass_pos ha (mul_nonneg hu hv) ((mul_le_of_le_one_left hv hu').trans hv') s).ne']

theorem bridge_compose (ha : Correlation A) (u : ℝ)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 1) (s b : Finset ι) :
    ∑ t, bridge A u (v*w) s t * bridge A v w t b = bridge A (u*v) w s b := by
  have e (t : Finset ι) :
      bridge A u (v*w) s t * bridge A v w t b =
        thin u s t * thin v t b * mass A w b / mass A (u*v*w) s := by
    have hn := (mass_pos ha (mul_nonneg hv hw) ((mul_le_of_le_one_left hw hv').trans hw') t).ne'
    unfold bridge
    rw [mul_assoc u,div_mul_div_comm, mul_right_comm (thin u s t),
      mul_div_mul_right _ _ hn,← mul_assoc]
  simp_rw [e]
  rw [← sum_div,← sum_mul,thin_mul]
  rfl

theorem relative_harmonic (ha : Correlation A) (u : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (s : Finset ι) :
    relative ρ A (u*v) s = ∑ t, bridge A u v s t * relative ρ A v t := by
  unfold relative bridge
  rw [signal_evolve ρ ha u v s hv hv',sum_div]
  refine sum_congr rfl fun t _ => ?_
  have hn := (mass_pos ha hv hv' t).ne'
  rw [div_mul_div_comm,mul_right_comm (thin u s t),mul_div_mul_right _ _ hn]
end OrdinaryLieb.Noise
