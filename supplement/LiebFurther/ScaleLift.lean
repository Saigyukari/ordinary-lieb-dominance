module
public import LiebFurther.ScaleThinning
public import OrdinaryLieb.RandomGrowth

/-! The large experiment. Two lifts of an invariant statistic are paired
over their common variables. This gives the hypergeometric multiplier.
Negative-binomial randomization gives precisely the compressed flow. -/

@[expose] public section
noncomputable section
namespace ScaleFlow
open Finset OrdinaryLieb.Growth
open scoped RealInnerProductSpace
variable {ι κ H K : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

def shared (e : ι ↪ κ) (t : Finset κ) : Finset ι := univ.filter fun i => e i ∈ t

omit [DecidableEq ι] [Fintype κ] in
theorem shared_iff (e : ι ↪ κ) (t : Finset κ) (b : Finset ι) :
    b ⊆ shared e t ↔ b.map e ⊆ t := by
  constructor
  · intro h j hj
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    exact (mem_filter.mp (h hi)).2
  intro h i hi
  exact mem_filter.mpr ⟨mem_univ _,h (mem_map.mpr ⟨i,hi,rfl⟩)⟩

theorem joint_count (e : ι ↪ κ) (b : Finset ι) :
    ∑ t ∈ powersetCard (Fintype.card ι) (univ : Finset κ),
      (if b ⊆ shared e t then (1:ℝ) else 0) =
      ((Fintype.card κ).choose (Fintype.card ι) : ℝ) *
        ratio (Fintype.card ι) (Fintype.card κ) b.card := by
  simp_rw [shared_iff]
  rw [sum_boole,card_filter_powersetCard_subset _ _ _ (subset_univ _)
      ((card_map e).le.trans (card_le_univ b)),card_univ,card_map,
    ratio_weight (card_le_univ b) (Fintype.card_le_of_embedding e)]

theorem joint_form (L : Layers ι H) (e : ι ↪ κ) (x y : H) :
    (∑ t ∈ powersetCard (Fintype.card ι) (univ : Finset κ), ⟪x,L.full (shared e t) y⟫) =
    ((Fintype.card κ).choose (Fintype.card ι) : ℝ) *
    ⟪x,L.diag (fun b => ratio (Fintype.card ι) (Fintype.card κ) b.card) y⟫ := by
  simp only [Layers.full,Layers.diag_apply,inner_sum,real_inner_smul_right]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun b _ => by rw [← sum_mul,joint_count,mul_assoc]

/-- The average of all n-label copies inside a larger object. -/
def liftMean (n : ℕ) (X : Finset κ → K) : K :=
  ((Fintype.card κ).choose n : ℝ)⁻¹ • ∑ s ∈ powersetCard n univ, X s

/-- The sole structural assumption on the larger experiment. For each
first copy, one chart identifies the intersection for every second copy. -/
def SharedPair (L : Layers ι H) (x y : H) (X Y : Finset κ → K) : Prop :=
  ∀ s ∈ powersetCard (Fintype.card ι) univ, ∃ e : ι ↪ κ,
    univ.map e = s ∧ ∀ t ∈ powersetCard (Fintype.card ι) univ,
      ⟪X s,Y t⟫ = ⟪x,L.full (shared e t) y⟫

theorem lift_pair {L : Layers ι H} {x y : H} {X Y : Finset κ → K}
    (hn : Fintype.card ι ≤ Fintype.card κ) (hp : SharedPair L x y X Y) :
    ⟪liftMean (Fintype.card ι) X,liftMean (Fintype.card ι) Y⟫ =
      ⟪x,L.diag (fun b => ratio (Fintype.card ι) (Fintype.card κ) b.card) y⟫ := by
  let C := ((Fintype.card κ).choose (Fintype.card ι):ℝ)
  let J := ⟪x,L.diag (fun b => ratio (Fintype.card ι) (Fintype.card κ) b.card) y⟫
  let S := powersetCard (Fintype.card ι) (univ : Finset κ)
  have hc : C ≠ 0 := by unfold C; exact_mod_cast (Nat.choose_pos hn).ne'
  have ht : (S.card:ℝ) = C := by simp [S,C]
  have he : ∑ s ∈ S, ⟪X s,∑ t ∈ S, Y t⟫ = ∑ _s ∈ S, C * J := by
    refine sum_congr rfl fun s hs => ?_
    obtain ⟨e,_,h⟩ := hp s hs
    rw [inner_sum,sum_congr rfl h]
    exact joint_form L e x y
  unfold liftMean
  rw [real_inner_smul_left,real_inner_smul_right,sum_inner,he,sum_const,nsmul_eq_mul,ht,
    inv_mul_cancel_left₀ hc,inv_mul_cancel_left₀ hc]

variable {L : Layers ι H} (O : Observation L) {x y : H} {u : ℝ}

/-- Mixing over the larger space only requires a finite number of
scalar negative-binomial moments. -/
theorem lift_series (hu : 0 < u) (hu' : u ≤ 1) (hx : O.E x = x) (y : H) :
    HasSum (fun r : ℕ => growProb (Fintype.card ι) u r *
      ⟪x,L.diag (fun b => ratio (Fintype.card ι) (r+Fintype.card ι) b.card) y⟫)
      ⟪x,O.growth u y⟫ := by
  rw [O.growth_eq,O.E_proj.symm,hx]
  simp only [Layers.flow,Layers.diag_apply,inner_sum,real_inner_smul_right,mul_sum,
    ← mul_assoc]
  exact hasSum_sum (fun b _ => (grow_moment (card_le_univ b) hu hu').mul_right ⟪x,L.part b y⟫)

/-- A genuine experiment at every larger order, with possibly different
ambient spaces. The result identifies the averaged bilinear form. -/
theorem randomized_growth
    {D : ℕ → Type*} [∀ r, NormedAddCommGroup (D r)] [∀ r, InnerProductSpace ℝ (D r)]
    (X Y : ∀ r : ℕ, Finset (Fin (r+Fintype.card ι)) → D r)
    (h : ∀ r, SharedPair L x y (X r) (Y r))
    (hu : 0 < u) (hu' : u ≤ 1) (hx : O.E x = x) :
    HasSum (fun r => growProb (Fintype.card ι) u r *
      ⟪liftMean (Fintype.card ι) (X r),liftMean (Fintype.card ι) (Y r)⟫)
      ⟪x,O.growth u y⟫ := by
  refine (lift_series O hu hu' hx y).congr_fun fun r => ?_
  rw [lift_pair (by simp) (h r),Fintype.card_fin]

/-- The smaller experiment measures the common prediction made from
the observations on each retained subset. -/
theorem randomized_shrink (x y : H) (u : ℝ) :
    (∑ s, toss u s * ⟪O.R s x,O.R s y⟫) = ⟪x,O.shrink u y⟫ := by
  rw [Observation.shrink,Observation.small,mix_apply,inner_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [real_inner_smul_right,(O.proj s).symm (O.R s x),(O.proj s).idem,(O.proj s).symm x]
end ScaleFlow
