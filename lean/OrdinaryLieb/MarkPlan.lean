module
public import OrdinaryLieb.EndpointValues

/-! Pay for upper Newton moments with distinct lower marks. The choice is uniform on the active type. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d : ℕ} {x t : ℝ} {μ : m.Partition} {S : Finset ℕ}


variable {L : Finset ℕ} {Q : ℕ → ℕ} {f : ℝ → ℝ}
structure Marks (b : ℕ) (L : Finset ℕ) (Q : ℕ → ℕ) : Prop where
  pos : ∀ l ∈ L, 0 < l
  order : ∀ l ∈ L, l ≤ Q l
  size : ∀ l ∈ L, Q l ≤ b

theorem Marks.le (a : Marks b L Q) (h : l ∈ L) : l ≤ b := (a.order l h).trans (a.size l h)

def spend (b : ℕ) (x t : ℝ) (L : Finset ℕ) : LF :=
  ∑ l ∈ L, (t * weight b x l) • read b l
def rate (b : ℕ) (x t : ℝ) (μ : m.Partition) (q l : ℕ) :=
  t * weight b x l / ((b.choose q:ℝ) * cost b q l μ)
def refund (b : ℕ) (x t : ℝ) (μ : m.Partition) (L : Finset ℕ) (Q : ℕ → ℕ) : LF :=
  ∑ l ∈ L, rate b x t μ (Q l) l • read b (Q l)
def keep (b : ℕ) (x t : ℝ) (L : Finset ℕ) : LF := baseline b x - spend b x t L

theorem spend_apply (b : ℕ) (x t : ℝ) (L : Finset ℕ) (f : ℝ → ℝ) :
    spend b x t L f = ∑ l ∈ L, t * weight b x l * read b l f := by
  simp [spend,LinearMap.sum_apply]
theorem keep_apply (b : ℕ) (x t : ℝ) (L : Finset ℕ) (f : ℝ → ℝ) :
    keep b x t L f = baseline b x f - spend b x t L f := rfl

theorem refund_apply (b : ℕ) (x t : ℝ) (μ : m.Partition) (L : Finset ℕ) (Q : ℕ → ℕ)
    (f : ℝ → ℝ) :
    refund b x t μ L Q f = ∑ l ∈ L, rate b x t μ (Q l) l * read b (Q l) f := by
  simp [refund,LinearMap.sum_apply]

theorem rate_nonneg (hx : 0 ≤ x) (ht : 0 ≤ t) (hl : l ≤ b) (μ : m.Partition) (q : ℕ) :
    0 ≤ rate b x t μ q l :=
  div_nonneg (mul_nonneg ht (weight_pos hl hx).le) (mul_nonneg (by positivity) (cost_pos ..).le)

theorem Marks.refund_le (a : Marks b L Q) (hx : 0 ≤ x) (ht : 0 ≤ t) (hf : Feasible b μ f) :
    refund b x t μ L Q f ≤ spend b x t L f := by
  rw [refund_apply,spend_apply]
  refine sum_le_sum fun l hl => ?_
  have hq := a.size _ hl
  have hp := mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hq) : (0:ℝ) < b.choose (Q l))
    (cost_pos b (Q l) l μ)
  rw [rate,div_mul_eq_mul_div,div_le_iff₀ hp]
  exact (mul_le_mul_of_nonneg_left (hf _ _ hq (a.order _ hl))
    (mul_nonneg ht (weight_pos (a.le hl) hx).le)).trans_eq (by ring)

theorem Marks.refund_nonneg (a : Marks b L Q) (hx : 0 ≤ x) (ht : 0 ≤ t)
    (μ : m.Partition) (hf : Positive b f) :
    0 ≤ refund b x t μ L Q f := by
  rw [refund_apply]
  exact sum_nonneg fun l hl => mul_nonneg (rate_nonneg hx ht (a.le hl) _ _) (hf.nonneg (a.size l hl))

theorem keep_bound (hL : ∀ l ∈ L, l ≤ b) (hx : 0 ≤ x) (ht : 0 ≤ t) (hf : Positive b f) :
    (1-t) * baseline b x f ≤ keep b x t L f := by
  rw [keep_apply,sub_mul,one_mul,sub_le_sub_iff_left,spend_apply,baseline_expand hf hx,mul_sum]
  simp only [mul_assoc]
  refine sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (hL i hi))) ?_
  intro i hi _
  have he := Nat.le_of_lt_succ (mem_range.mp hi)
  exact mul_nonneg ht (mul_nonneg (weight_pos he hx).le (hf.nonneg he))

theorem base_nonneg (hx : 0 ≤ x) (hf : Positive b f) : 0 ≤ baseline b x f := by
  rw [baseline_expand hf hx]
  refine sum_nonneg fun i hi => ?_
  have he := Nat.le_of_lt_succ (mem_range.mp hi)
  exact mul_nonneg (weight_pos he hx).le (hf.nonneg he)

theorem keep_nonneg (hL : ∀ l ∈ L, l ≤ b) (hx : 0 ≤ x) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hf : Positive b f) : 0 ≤ keep b x t L f :=
  (mul_nonneg (sub_nonneg.mpr ht') (base_nonneg hx hf)).trans (keep_bound hL hx ht hf)


theorem Marks.certify (a : Marks b L Q) (h : Bounds b x μ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (he : ∀ S, Valid b μ S → 0 < S.card → Even S.card →
      1 ≤ keep b x t L (unitRow b μ S) + refund b x t μ L Q (unitRow b μ S)) :
    Certificate b x μ := by
  refine ⟨refund b x t μ L Q - spend b x t L,fun f _ hf => sub_nonpos.mpr
    (a.refund_le h.nonneg ht hf), fun S hS => ?_⟩
  have hf := h.row_pos hS
  have hr := a.refund_nonneg h.nonneg ht μ hf
  have hu : alternating b (unitRow b μ S) ≤
      keep b x t L (unitRow b μ S) + refund b x t μ L Q (unitRow b μ S) := by
    rw [h.alt hS]
    rcases Nat.eq_zero_or_pos S.card with hz|hp
    · rw [hz,pow_zero,keep_apply,spend_apply,sum_eq_zero,sub_zero]
      · have hh := h.R_le hS
        rw [hz,R,range_zero,prod_empty] at hh
        exact hh.trans (le_add_of_nonneg_right hr)
      exact fun i hi => by rw [read_high _ _ (hz.trans_lt (a.pos i hi)) (a.le hi),mul_zero]
    rcases Nat.even_or_odd S.card with hv|hv
    · rw [hv.neg_one_pow];exact he _ hS hp hv
    rw [hv.neg_one_pow]
    exact (by norm_num : (-1:ℝ) ≤ 0).trans (add_nonneg
      (keep_nonneg (fun _ hh => a.le hh) h.nonneg ht ht' hf) hr)
  rw [keep_apply,unitRow] at hu
  simp only [map_smul,smul_eq_mul,← mul_sub,← mul_add] at hu
  rw [LinearMap.sub_apply]
  exact (le_of_mul_le_mul_left hu (inv_pos.mpr (h.den_pos hS))).trans_eq (by ring)

theorem Marks.easy (a : Marks b L Q) (h : Bounds b x μ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hS : Valid b μ S) (hR : 1 ≤ (1-t)* R b x S.card) :
    1 ≤ keep b x t L (unitRow b μ S) + refund b x t μ L Q (unitRow b μ S) :=
  let hf := h.row_pos hS
  hR.trans ((mul_le_mul_of_nonneg_left (h.R_le hS) (sub_nonneg.mpr ht')).trans
    ((keep_bound (fun _ hl => a.le hl) h.nonneg ht hf).trans
      (le_add_of_nonneg_right (a.refund_nonneg h.nonneg ht μ hf))))

end OrdinaryLieb.Spectral
