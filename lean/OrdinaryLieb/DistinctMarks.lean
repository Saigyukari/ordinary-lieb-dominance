module
public import OrdinaryLieb.RowRatios

/-! For a wide diagram give each difficult upper moment its own lower mark. Pair the two contributions by AM–GM. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d : ℕ} {x t : ℝ} {μ : m.Partition} {S : Finset ℕ}


def wideRef (b : ℕ) := (0.37:ℝ) * b - 2
def threshold (b : ℕ) := 24*b/25
def lowIndex (b q : ℕ) := b/3 + (b-q)
def highIndex (b l : ℕ) := b - (l-b/3)
def separate (b : ℕ) := (Ioc (threshold b) b).image (lowIndex b)
structure Wide (b q l : ℕ) : Prop where
  big : 68 ≤ b
  upper : q ≤ b
  lower : threshold b < q
  mark : l = lowIndex b q

theorem Wide.order (a : Wide b q l) : 0 < l ∧ l < q ∧ b-q < q-l := by
  rcases a with ⟨hb,hq,ht,rfl⟩
  unfold threshold at ht
  unfold lowIndex;omega
theorem Wide.mem (a : Wide b q l) : l ∈ separate b :=
  mem_image.mpr ⟨q,mem_Ioc.mpr ⟨a.lower,a.upper⟩,a.mark.symm⟩
theorem Wide.high (a : Wide b q l) : highIndex b l = q := by
  rw [a.mark,highIndex,lowIndex,Nat.add_sub_cancel_left,Nat.sub_sub_self a.upper]
theorem wide_of_mem (hb : 68 ≤ b) (h : l ∈ separate b) :
    Wide b (highIndex b l) l := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp h
  have ha : Wide b q (lowIndex b q) := ⟨hb,(mem_Ioc.mp hq).2,(mem_Ioc.mp hq).1,rfl⟩
  rw [ha.high];exact ha
theorem separate_marks (hb : 68 ≤ b) : Marks b (separate b) (highIndex b) :=
  ⟨fun _ h => (wide_of_mem hb h).order.1,fun _ h => (wide_of_mem hb h).order.2.1.le,
    fun _ h => (wide_of_mem hb h).upper⟩

def payout (b : ℕ) (x : ℝ) (μ : m.Partition) (q l : ℕ) :=
  weight b x l * V b q / ((b.choose q:ℝ)*cost b q l μ)

theorem payout_pos (hb : 2 ≤ b) (hx : 0 ≤ x) (μ : m.Partition) (hq : q ≤ b)
    (hl : l ≤ b) : 0 < payout b x μ q l :=
  div_pos (mul_pos (weight_pos hl hx) (V_pos hb hq))
    (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hq)) (cost_pos ..))

theorem Wide.earns (a : Wide b q l) (h : Bounds b x μ) (hv : Valid b μ S)
    (he : S.card = q) :
    payout b x μ q l / 2 ≤
      refund b x (1/2) μ (separate b) (highIndex b) (unitRow b μ S) := by
  rw [refund_apply]
  have hm := separate_marks a.big
  have hf := h.row_pos hv
  refine le_trans ?_ (single_le_sum (f:=fun i =>
    rate b x (1/2) μ (highIndex b i) i * read b (highIndex b i) (unitRow b μ S))
      (fun i hi => mul_nonneg (rate_nonneg h.nonneg (by norm_num) (hm.le hi) _ _)
        (hf.nonneg (hm.size i hi))) a.mem)
  rw [a.high]
  have ht := h.V_le hv
  rw [he] at ht
  exact le_trans (le_of_eq (show payout b x μ q l / 2 = rate b x (1/2) μ q l * V b q by
    unfold payout rate;ring)) (mul_le_mul_of_nonneg_left ht
      (rate_nonneg h.nonneg (by norm_num) (hm.le a.mem) _ _))

theorem wide_certificate (hb : 68 ≤ b) (a : Bounds b x μ)
    (h₁ : Easy b x (1/2) 1) (h₂ : Easy b x (1/2) (threshold b))
    (hp : ∀ q l, Wide b q l → ∀ S, Valid b μ S → S.card=q →
      1 ≤ baseline b x (unitRow b μ S) * payout b x μ q l) : Certificate b x μ := by
  have hm := separate_marks hb
  refine hm.certify a (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) fun S hv hj _ => ?_
  by_cases he : S.card ≤ threshold b
  · exact hm.easy a (by norm_num) (by norm_num) hv
      (easy_middle a (by norm_num) (by unfold threshold;omega) h₁ h₂ hj he)
  have hw : Wide b S.card (lowIndex b S.card) := ⟨hb,hv.2,lt_of_not_ge he,rfl⟩
  have hf := a.row_pos hv
  have ht := keep_bound (fun _ hi => hm.le hi) a.nonneg (by norm_num : (0:ℝ) ≤ 1/2) hf
  refine le_trans ?_ (add_le_add ht (hw.earns a hv rfl))
  have hn := base_nonneg a.nonneg hf
  have hn' := payout_pos a.size a.nonneg μ hv.2 (hm.le hw.mem)
  nlinarith [hp _ _ hw S hv rfl,sq_nonneg
    (baseline b x (unitRow b μ S) - payout b x μ S.card (lowIndex b S.card))]

end OrdinaryLieb.Spectral
