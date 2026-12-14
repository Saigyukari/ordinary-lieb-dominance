module
public import OrdinaryLieb.RowLaw

/-! Differentiation of retention by deleting one extra site. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Gauss
open Real MeasureTheory Finset Filter

variable {ι κ : Type*} [Fintype ι] [DecidableEq κ] (a : κ → ι → ℂ) {s S : Finset κ}
  {i : κ} {r : ℝ}

omit [DecidableEq κ] in
theorem avg_congr {q q' : κ → ℝ} (h : ∀ i ∈ s, q i = q' i) :
    avg a q s = avg a q' s := by
  apply integral_congr_ae
  refine Eventually.of_forall fun g => ?_
  exact prod_congr rfl fun j hj => by rw [h j hj]

theorem avg_insert (hi : i ∈ s) (hne : i ∉ S) (r : ℝ) :
    avg a (schedule (insert i S) r) s =
      r*avg a (schedule S r) s + (1-r)*avg a (schedule S r) (s.erase i) := by
  have hh := (block_ok a (schedule S r) s).cmul r
  have hd := (block_ok a (schedule S r) (s.erase i)).cmul (1-r)
  have he : block a (schedule (insert i S) r) (s.erase i) = block a (schedule S r) (s.erase i) := by
    funext g
    exact prod_congr rfl fun j hj => by simp [schedule,(mem_erase.mp hj).1]
  unfold avg
  rw [← integral_const_mul,← integral_const_mul,← integral_add hh.int hd.int]
  apply integral_congr_ae
  refine Eventually.of_forall fun g => ?_
  dsimp only
  rw [block_split _ _ hi,block_split a (schedule S r) hi,he]
  simp only [schedule,mem_insert_self,↓reduceIte,hne,factor]
  ring

theorem retention (h : S ⊆ s) (r : ℝ) :
    ∃ d, HasDerivAt (fun t => avg a (schedule S t) s) d r ∧
      r*d = ∑ j ∈ S, (avg a (schedule S r) s-avg a (schedule S r) (s.erase j)) := by
  induction S using Finset.induction_on generalizing s with
  | empty =>
    refine ⟨0,?_,by simp⟩
    have h0 (t : ℝ) : schedule (∅ : Finset κ) t = 1 := by ext; simp [schedule]
    simp_rw [h0]
    exact hasDerivAt_const _ _
  | @insert i S hi ih =>
    have ⟨hi',hs⟩ := insert_subset_iff.mp h
    have ht : S ⊆ s.erase i := fun j hj =>
      mem_erase.mpr ⟨fun he => hi (he ▸ hj),hs hj⟩
    obtain ⟨d,hd,hde⟩ := ih hs
    obtain ⟨e,he,hee⟩ := ih ht
    have hu := ((hasDerivAt_id' r).mul hd).add (((hasDerivAt_id' r).const_sub 1).mul he)
    refine ⟨1 * avg a (schedule S r) s + r * d + (-1 * avg a (schedule S r) (s.erase i) + (1 - r) * e),?_,?_⟩
    · simp_rw [avg_insert a hi' hi]
      exact hu
    have heq : avg a (schedule (insert i S) r) (s.erase i) =
        avg a (schedule S r) (s.erase i) := by
      apply avg_congr
      intro j hj
      simp [schedule,(mem_erase.mp hj).1]
    have hsum : (∑ j ∈ S, (avg a (schedule (insert i S) r) s-
        avg a (schedule (insert i S) r) (s.erase j))) = r*(r*d)+(1-r)*(r*e) := by
      rw [hde,hee,mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      have hi'' : i ∈ s.erase j := mem_erase.mpr ⟨fun he' => hi (he' ▸ hj),hi'⟩
      rw [avg_insert a hi' hi,avg_insert a hi'' hi,
        show (s.erase j).erase i = (s.erase i).erase j from erase_right_comm]
      ring
    rw [sum_insert hi,hsum,heq,avg_insert a hi' hi]
    ring

variable [Fintype κ]
def curve (a : κ → ι → ℂ) (S : Finset κ) (t : ℝ) := log (avg a (schedule S t) univ)
def debt (a : κ → ι → ℂ) (S : Finset κ) (t : ℝ) (i : κ) := loss a (schedule S t) univ i

theorem curve_deriv (ha : ∀ i, energy (a i) = 1) (S : Finset κ)
    (hr : 0 ≤ r) (hu : r ≤ 1) :
    ∃ d, HasDerivAt (curve a S) d r ∧ r*d = ∑ i ∈ S, debt a S r i := by
  obtain ⟨d,hd,he⟩ := retention a (subset_univ S) r
  have hp := avg_pos ha (scheduled S hr hu) univ
  refine ⟨_,hd.log hp.ne',?_⟩
  rw [← mul_div_assoc,he,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sub_div,div_self hp.ne']
  rfl

theorem curve_one (S : Finset κ) : curve a S 1 = log (avg a 1 univ) := by
  rw [curve,show schedule S 1 = 1 by ext;simp [schedule]]

theorem curve_zero : curve a univ 0 = 0 := by
  simp [curve,avg,schedule,block,factor]

end OrdinaryLieb.Gauss
