module
public import OrdinaryLieb.RegularWidths

/-! Cancel the slopes of the two supporting lines column by column. Each mark uses a share of the retained reference. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d : ℕ} {x t : ℝ} {μ : m.Partition} {S : Finset ℕ}


variable {y : ℝ} {L : Finset ℕ}

theorem Bounds.gTotal_pos (a : Bounds b x μ) (hy : y ≤ x) (hd : b-q < q-l) :
    0 < gTotal b q l x y :=
  sum_pos (fun i _ => a.gSlope_pos hy i) ⟨b-q,mem_Ico.mpr ⟨le_rfl,hd⟩⟩

def share (b q l : ℕ) (x t y : ℝ) :=
  rebate b q l x t y * kTotal b q l y / (amplified b q l x y * gTotal b q l x y)

def flat (b q l : ℕ) (x t y : ℝ) :=
  share b q l x t y * amplified b q l x y + rebate b q l x t y

theorem Bounds.share_nonneg (a : Bounds b x μ) (hq : q ≤ b) (hd : b-q < q-l)
    (hy : 0 ≤ y) (hy' : y ≤ x) (ht : 0 ≤ t) :
    0 ≤ share b q l x t y :=
  div_nonneg (mul_nonneg (rebate_nonneg a.size a.nonneg ht hy hq (by omega) hd.le)
    (kTotal_nonneg hy ..)) (mul_pos (a.amplified_pos hy' hq _) (a.gTotal_pos hy' hd)).le

theorem Bounds.flat_le (a : Bounds b x μ) (hs : Valid b μ S) (he : S.card = q)
    (hd : b-q < q-l) (hy : 0 ≤ y) (hy' : y ≤ x) (ht : 0 ≤ t) :
    flat b q l x t y ≤ share b q l x t y * baseline b x (unitRow b μ S) +
      rate b x t μ q l * V b q := by
  subst q
  have h₁ := mul_le_mul_of_nonneg_left (a.profile_tangent hs hy' l) (a.share_nonneg hs.2 hd hy hy' ht)
  have h₂ := a.rebate_tangent hd.le hy hs.2 (by omega) ht
  have h₃ : share b S.card l x t y * (amplified b S.card l x y * gTotal b S.card l x y) =
      rebate b S.card l x t y * kTotal b S.card l y :=
    div_mul_cancel₀ _ (mul_pos (a.amplified_pos hy' hs.2 l) (a.gTotal_pos hy' hd)).ne'
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [flat]
  linarith only [congrArg (· * (average μ (overlap b S.card l)-y)) h₃]

theorem Bounds.balanced (a : Bounds b x μ) (hs : Valid b μ S) (he : S.card = q)
    (hm : ∀ l ∈ L, b-q < q-l) (hy : 0 ≤ y) (hy' : y ≤ x) (ht : 0 ≤ t)
    (h₁ : ∑ l ∈ L, share b q l x t y ≤ 1-t) (h₂ : 1 ≤ ∑ l ∈ L, flat b q l x t y) :
    1 ≤ keep b x t L (unitRow b μ S) + Reward b x t μ q L := by
  have hq : q ≤ b := he ▸ hs.2
  have hf := a.row_pos hs
  have h := sum_le_sum (fun l hl => a.flat_le hs he (hm l hl) hy hy' ht)
  rw [sum_add_distrib,← sum_mul] at h
  exact (h₂.trans h).trans (add_le_add_left ((mul_le_mul_of_nonneg_right h₁ (base_nonneg a.nonneg hf)).trans
    (keep_bound (fun l hl => by have := hm l hl;omega) a.nonneg ht hf)) _)


variable {w : ℕ}

theorem exceptional_width (hq : q ≤ b) (hb : b ≤ q+1) (he : Even q) (hw : b-q < q-w)
    (ht : 0 ≤ t) (ht' : t ≤ 3/4) (hr : Easy b x t (q-2))
    (test : ∀ {m : ℕ} {μ : m.Partition}, Bounds b x μ → ∀ S, Valid b μ S → S.card = q →
      (∀ l ∈ Ico 1 (1+w), b-q < q-l) →
      1 ≤ keep b x t (Ico 1 (1+w)) (unitRow b μ S) + Reward b x t μ q (Ico 1 (1+w))) :
    Uniform b x := by
  intro m μ a
  refine top_only a ht (by linarith) hq hb he (easy_two a (Or.inl ht')) hr
    (L:=Ico 1 (1+w)) ?_ (fun S hs hj => test a S hs hj ?_)
  · intro l hl
    have := mem_Ico.mp hl
    omega
  intro l hl
  have := mem_Ico.mp hl
  omega

theorem balanced_width (he : Even b) (hw : w < b) (hy : 0 ≤ y) (hy' : y ≤ x)
    (ht : 0 ≤ t) (ht' : t ≤ 3/4) (hr : Easy b x t (b-2))
    (h₁ : ∑ l ∈ Ico 1 (1+w), share b b l x t y ≤ 1-t)
    (h₂ : 1 ≤ ∑ l ∈ Ico 1 (1+w), flat b b l x t y) : Uniform b x := by
  refine exceptional_width (w:=w) le_rfl (by omega) he (by omega) ht ht' hr ?_
  exact fun a _ hs hj hm => a.balanced hs hj hm hy hy' ht h₁ h₂

end OrdinaryLieb.Spectral
