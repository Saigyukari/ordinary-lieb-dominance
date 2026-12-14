module
public import OrdinaryLieb.Optics

/-! Orthogonality of different occupation numbers under a radial weight.
The weight may have either sign. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Gauss
open MeasureTheory ComplexConjugate Filter Finset

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {Z : α → ℂ} {W : α → ℝ}

structure Weight (μ : Measure α) (W : α → ℝ) : Prop where
  int : ∀ {g : α → ℝ}, Moments μ g → Integrable (fun z => g z * W z) μ
  cint : ∀ {g : α → ℂ}, Moments μ g → Integrable (fun z => g z * (W z:ℂ)) μ

theorem Weight.of_two (h : MemLp W 2 μ) : Weight μ W :=
  ⟨fun hg => hg.times h,fun hg => hg.times h.ofReal⟩

theorem Weight.mul {f : α → ℝ} (h : Weight μ W) (hf : Moments μ f) :
    Weight μ (fun z => f z*W z) := by
  constructor
  · intro g hg
    simp_rw [← mul_assoc]
    exact h.int (hg.mul hf)
  intro g hg
  simp_rw [Complex.ofReal_mul, ← mul_assoc]
  exact h.cint (hg.mul hf.complex)

def Circular (μ : Measure α) (Z : α → ℂ) (W : α → ℝ) :=
  ∀ c : ℂ, ‖c‖ = 1 → ∃ ρ : α → α, MeasurePreserving ρ μ μ ∧
    (∀ z, Z (ρ z) = c*Z z) ∧ (∀ z, W (ρ z) = W z)

theorem circular_scalar {f : ℝ → ℝ} :
    Circular γ (fun z => z) (fun z => f (‖z‖^2)) := by
  intro c hc
  exact ⟨_,phase_law hc,fun _ => rfl,fun z => by simp [hc]⟩

theorem Circular.mul {f : ℝ → ℝ} (h : Circular μ Z W) :
    Circular μ Z (fun z => f (‖Z z‖^2)*W z) := by
  intro c hc
  obtain ⟨ρ,hρ,he,hw⟩ := h c hc
  exact ⟨ρ,hρ,he,fun z => by dsimp only; rw [he,hw,norm_mul,hc,one_mul]⟩

variable [IsProbabilityMeasure μ]

theorem off_diag (hz : Moments μ Z) (hw : Weight μ W) (hc : Circular μ Z W)
    {i j : ℕ} (hne : i ≠ j) :
    (∫ z, Z z^i * conj (Z z^j) * (W z:ℂ) ∂μ) = 0 := by
  obtain ⟨c,hc1,hc2⟩ := separating_phase hne
  obtain ⟨ρ,hρ,he,hh⟩ := hc c hc1
  have hi := hw.cint ((hz.pow i).mul (hz.pow j).star)
  have h := transfer hρ hi.aestronglyMeasurable
  let I := ∫ z, Z z^i * conj (Z z^j) * (W z:ℂ) ∂μ
  have ht : c^j * I = c^i * I := by
    change c^j * (∫ z, Z z^i * conj (Z z^j) * (W z:ℂ) ∂μ) = _
    rw [← h]
    unfold I
    rw [← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    dsimp only
    rw [he,hh,mul_pow,mul_pow,map_mul]
    have hmul : c^j * conj (c^j) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,norm_pow,hc1]
      simp
    calc
      _ = (c^j*conj (c^j)) * (c^i*(Z z^i*conj (Z z^j)*(W z:ℂ))) := by ring
      _ = _ := by rw [hmul,one_mul]
  exact (mul_eq_zero.mp (show (c^j-c^i)*I = 0 by rw [sub_mul,ht,sub_self])).resolve_left
    (sub_ne_zero.mpr hc2.symm)

def series (s : Finset ℕ) (a : ℕ → ℂ) (z : ℂ) := ∑ k ∈ s, a k*z^k

theorem phase_integral (hz : Moments μ Z) (hw : Weight μ W) (hc : Circular μ Z W)
    (s : Finset ℕ) (a : ℕ → ℂ) :
    (∫ z, ‖series s a (Z z)‖^2 * W z ∂μ) =
      ∑ k ∈ s, ‖a k‖^2 * ∫ z, (‖Z z‖^2)^k * W z ∂μ := by
  let f (i j : ℕ) (z : α) := (a i*conj (a j))*(Z z^i*conj (Z z^j)*(W z:ℂ))
  have hi (i j : ℕ) : Integrable (f i j) μ :=
    (hw.cint ((hz.pow i).mul (hz.pow j).star)).const_mul _
  have h : (fun z => ((‖series s a (Z z)‖^2 * W z:ℝ):ℂ)) =
      fun z => ∑ i ∈ s, ∑ j ∈ s, f i j z := by
    funext z
    rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    unfold series f
    rw [map_sum, sum_mul, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul]
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,h,integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => hi i j)),Complex.ofReal_sum]
  apply sum_congr rfl
  intro i his
  rw [integral_finsetSum _ (fun j _ => hi i j),sum_eq_single_of_mem i his]
  · unfold f
    rw [integral_const_mul,Complex.ofReal_mul,← integral_complex_ofReal]
    simp_rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,Complex.ofReal_mul]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by dsimp only; rw [← pow_mul,← pow_mul,Nat.mul_comm]
  · intro j _ hn
    unfold f
    rw [integral_const_mul,off_diag hz hw hc hn.symm,mul_zero]

end OrdinaryLieb.Gauss
