module
public import OrdinaryLieb.ModePair
public import OrdinaryLieb.RadialLift

/-! Lower bound on deleting any two labels from a Gaussian product. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Gauss
open Real MeasureTheory Finset ComplexConjugate Fock Filter
variable {ι κ : Type*} [Fintype ι] {a b : ι → ℂ}

theorem surplus_nonneg (ha : energy a = 1) (hb : energy b = 1) (z : κ → ι → ℂ) (s : Finset κ) :
    0 ≤ ∫ g, surplus (‖lin a g‖^2) (‖lin b g‖^2) (block z 1 s g) ∂law ι := by
  obtain ⟨c,hc,hac,hb'⟩ := rephase a b
  obtain ⟨h1,h2,h3,h4⟩ := modes ha (hc.trans hb) hac
  let m := ‖corr a b‖
  let u := unitize (a+c) (P m)
  let v := unitize (a-c) (Q m)
  let R := fun w : (ι → ℂ) × (ℂ × ℂ) => fresh u v w.1 w.2
  have hR : MeasurePreserving R ((law ι).prod pair) (law ι) := fresh_law h1 h2
  have hA := (lin_moments a).norm.pow 2
  have hB := (lin_moments b).norm.pow 2
  have h := (((((hA.mul hB).cmul 5).sub ((hA.add hB).cmul 4)).add (Moments.const 3)).mul
    (block_ok z 1 s)).int
  have hi := (hR.integrable_comp h.aestronglyMeasurable).mpr h
  dsimp only [Function.comp_def] at hi
  unfold surplus
  rw [← transfer hR h.aestronglyMeasurable,integral_prod _ hi]
  apply integral_nonneg
  intro g
  have he (w : ℂ × ℂ) : lin a (fresh u v g w) = (√(P m):ℂ)*w.1+(√(Q m):ℂ)*w.2 ∧
      lin c (fresh u v g w) = (√(P m):ℂ)*w.1-(√(Q m):ℂ)*w.2 := by
    have hS : lin (a+c) (fresh u v g w) = 2*(√(P m):ℂ)*w.1 := by
      rw [fresh,lin_refresh,show corr (a+c) v = 0 by unfold v unitize; rw [
        corr_scalar',h3,mul_zero],mul_zero,add_zero]
      exact unitize_lin h1 _ _
    have hD : lin (a-c) (fresh u v g w) = 2*(√(Q m):ℂ)*w.2 := unitize_lin h2 _ _
    rw [lin_plus] at hS
    rw [lin_minus] at hD
    constructor
    · linear_combination (hS+hD)/2
    · linear_combination (hS-hD)/2
  change 0 ≤ ∫ w, surplus (‖lin a (fresh u v g w)‖^2) (‖lin b (fresh u v g w)‖^2)
    (block z 1 s (fresh u v g w)) ∂pair
  simp_rw [← hb',fun w => (he w).1,fun w => (he w).2,spectator]
  exact mode_surplus (norm_nonneg _) h4 _

variable [DecidableEq κ] {z : κ → ι → ℂ} {s : Finset κ} {i j : κ}

theorem two_pure (ha : ∀ i, energy (z i) = 1) (hi : i ∈ s) (hj : j ∈ s) (hne : j ≠ i) :
    4*(avg z 1 (s.erase i)+avg z 1 (s.erase j)) ≤
      5*avg z 1 s+3*avg z 1 ((s.erase i).erase j) := by
  have h := surplus_nonneg (ha i) (ha j) z ((s.erase i).erase j)
  have he (g : ι → ℂ) : surplus (‖lin (z i) g‖^2) (‖lin (z j) g‖^2)
      (block z 1 ((s.erase i).erase j) g) =
      (5*block z 1 s g+3*block z 1 ((s.erase i).erase j) g) -
        4*(block z 1 (s.erase i) g+block z 1 (s.erase j) g) := by
    rw [block_split z 1 hi,block_split z 1 (mem_erase.mpr ⟨hne,hj⟩ : j ∈ s.erase i),
      block_split z 1 (mem_erase.mpr ⟨hne.symm,hi⟩ : i ∈ s.erase j),show (s.erase j).erase i = (s.erase i).erase j from erase_right_comm]
    simp [factor,surplus]
    ring
  have hs := (block_ok z 1 s).cmul 5
  have hd := (block_ok z 1 ((s.erase i).erase j)).cmul 3
  have hu := block_ok z 1 (s.erase i)
  have hv := block_ok z 1 (s.erase j)
  simp_rw [he] at h
  rw [integral_sub (hs.add hd).int ((hu.add hv).cmul 4).int,integral_add hs.int hd.int,
    integral_const_mul,integral_const_mul,integral_const_mul,integral_add hu.int hv.int] at h
  exact sub_nonneg.mp h

theorem two_removal [Fintype κ] (ha : ∀ i, energy (z i) = 1)
    {q : κ → ℝ} (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (hi : i ∈ s) (hj : j ∈ s) (hne : j ≠ i) :
    (1-4/3*(loss z q s i+loss z q s j))*avg z q s ≤ avg z q ((s.erase i).erase j) := by
  have h := two_pure (padded_energy ha hq) hi hj hne
  have he (t : Finset κ) : avg (padded z q) 1 t = avg z q t := by simp [avg_pad z hq]
  simp_rw [he] at h
  have hp := avg_pos ha hq s
  unfold loss
  field_simp
  linarith only [h]

end OrdinaryLieb.Gauss
