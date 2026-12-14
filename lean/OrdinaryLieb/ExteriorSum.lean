module
public import OrdinaryLieb.ExteriorCost

/-! Allocate the exterior estimate across the possible next boxes,
with no restriction on how many boxes have already been observed. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Chains
open Finset YoungDiagram Young Exchange
open scoped Classical
variable {x y u v : YoungDiagram} {h w : ℕ}

def charge (x : YoungDiagram) (h : ℕ) (y : YoungDiagram) :=
  if (h:ℝ) < alpha x y then chance x y * exterior h (alpha x y) else 0

theorem charge_nonneg (x y : YoungDiagram) (h : ℕ) : 0 ≤ charge x h y := by
  rw [charge]
  split
  next ha =>
    have hc := chance_pos x y
    have h₀ : 0 < alpha x y := lt_of_le_of_lt (Nat.cast_nonneg _) ha
    unfold exterior
    positivity
  exact le_rfl

theorem charge_total (hx : x ≤ rect h w) (hh : 0 < h) (hw : h ≤ w) :
    (∑ y ∈ heads x, charge x h y) ≤ ((x ⊔ rect h h).card:ℝ) - (h:ℝ)^2 := by
  let v := x ⊔ rect h h
  have hs : rect h h ≤ v := le_sup_right
  have hc : rect h h ≤ rect h w := le_rect_iff.mpr (by simp [hh,hw])
  have hl : v.colLen 0 ≤ h := (le_rect_iff.mp (sup_le hx hc)).1
  let f := fun y => chance v y * exterior h (alpha v y)
  let s := (heads x).filter fun y => (h:ℝ) < alpha x y
  let g := fun y => y ⊔ rect h h
  have H (y : YoungDiagram) (hy : y ∈ s) :
      g y ∈ heads v ∧ alpha v (g y) = alpha x y ∧ chance x y ≤ chance v (g y) := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
    have ho := outside h₁ h₂
    have ht := head_join h₁ ho
    exact ⟨ht.1,ht.2.1,chance_join h₁ ho⟩
  have inj : Set.InjOn g ↑s := by
    intro a ha b hb he
    refine head_inj (mem_filter.mp ha).1 (mem_filter.mp hb).1 ?_
    rw [← (H a ha).2.1,← (H b hb).2.1,he]
  refine le_trans (b := ∑ z ∈ heads v, f z) ?_ (exterior_mean hs hl hh)
  calc
    _ = ∑ y ∈ s, chance x y * exterior h (alpha x y) := (sum_filter _ _).symm
    _ ≤ ∑ y ∈ s, f (g y) := by
      apply sum_le_sum
      intro y hy
      obtain ⟨h₁,h₂,h₃⟩ := H y hy
      rw [← h₂]
      exact mul_le_mul_of_nonneg_right h₃ (exterior_nonneg hs hl hh h₁)
    _ = ∑ z ∈ s.image g, f z := (sum_image inj).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro z hz
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
        exact (H _ hy).1
      exact fun z hz _ => mul_nonneg (chance_pos ..).le (exterior_nonneg hs hl hh hz)

theorem local_cost (hx : 0 < x.card) (hh : 0 < h) (hw : h ≤ w) (hT : 4*w ≤ 11*h)
    (hs : x ≤ u) (hi : rect h h ≤ u) (hr : u ≤ rect h w) (hy : y ∈ heads x) :
    chance x y * (rate x y u*(rate x y u + (alpha x y)^2 - (h:ℝ)^2)) ≤
      ceiling h w*(flux x y u - flux x y (x ⊔ rect h h) + charge x h y) := by
  have ht : 0 < ceiling h w := ceiling_pos (Nat.cast_pos.mpr hh) (Nat.cast_le.mpr hw)
  have hm := rate_mono (mem_heads.mp hy).1 (le_sup_left (b := rect h h)) (sup_le hs hi)
  by_cases he : y ≤ u
  · have hf := rate_upper hx hy hs hr (he.trans hr)
    have hg : alpha x y ≤ w := (alpha_bounds hy (he.trans hr)).2.le
    have hu : (4:ℝ)*w ≤ 11*h := by exact_mod_cast hT
    have h₀ (ha : alpha x y ≤ h) :
        rate x y (x ⊔ rect h h) ≤ (h:ℝ)^2-(alpha x y)^2 := by
      by_cases hc : y ≤ x ⊔ rect h h
      · exact rate_core hx hh hy hc
      rw [rate_none hc]
      have hl := (alpha_bounds hy (he.trans hr)).1
      nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show (0:ℝ) ≤ h+alpha x y by linarith)]
    have hk := cost_estimate (Nat.cast_pos.mpr hh) hu (rate_nonneg ..) hm hf hg h₀
      (fun ha => rate_none (outside hy ha))
    refine (mul_le_mul_of_nonneg_left hk (chance_pos ..).le).trans_eq ?_
    rw [charge,← chance_rate,← chance_rate]
    split <;> ring
  have hz := rate_none (x := x) he
  rw [hz,zero_mul,mul_zero]
  exact mul_nonneg ht.le (add_nonneg
    (sub_nonneg.mpr (flux_mono (mem_heads.mp hy).1 le_sup_left (sup_le hs hi)))
    (charge_nonneg ..))

theorem exterior_total (hx : 0 < x.card) (hh : 0 < h) (hw : h ≤ w) (hT : 4*w ≤ 11*h)
    (hs : x ≤ u) (hi : rect h h ≤ u) (hr : u ≤ rect h w) :
    (∑ y ∈ heads x, chance x y * (rate x y u*(rate x y u + (alpha x y)^2 - (h:ℝ)^2))) ≤
      ceiling h w * ((u.card:ℝ)-(h:ℝ)^2) := by
  refine (sum_le_sum (fun y hy => local_cost hx hh hw hT hs hi hr hy)).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,flux_total hs,flux_total le_sup_left]
  exact mul_le_mul_of_nonneg_left (by linarith [charge_total (hx := hs.trans hr) hh hw])
    (ceiling_pos (Nat.cast_pos.mpr hh) (Nat.cast_le.mpr hw)).le

end OrdinaryLieb.Chains
