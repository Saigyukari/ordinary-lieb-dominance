module
public import OrdinaryLieb.MarkPlan

/-! The ratio sequence decreases. Only two endpoints have to be controlled below the last even index. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d : ℕ} {x t : ℝ} {μ : m.Partition} {S : Finset ℕ}


theorem R_zero (b : ℕ) (x : ℝ) : R b x 0 = 1 := by simp [R]
theorem R_succ (b : ℕ) (x : ℝ) (q : ℕ) : R b x (q+1) = R b x q * ratio b x q :=
  prod_range_succ _ _

theorem ratio_anti (hb : 2 ≤ b) (hx : 0 ≤ x) (h : i ≤ j) (hj : j < b) :
    ratio b x j ≤ ratio b x i := by
  have he (k : ℕ) : ratio b x k = (x+3*b-1-k)/(x+1+k) * (((b:ℝ)-k)/(2*b-2-k)) := by
    rw [ratio];ring
  have ht : (j:ℝ) < b := by exact_mod_cast hj
  have hl : (i:ℝ) ≤ j := by exact_mod_cast h
  rw [he,he]
  refine mul_le_mul (div_le_div₀ (by linarith [nat2 hb]) (by linarith) (by positivity) (by linarith)) ?_
    (div_nonneg (by linarith) (denom_pos hb hj).le) (div_nonneg (by linarith [nat2 hb]) (by positivity))
  rw [div_le_div_iff₀ (denom_pos hb hj) (denom_pos hb (h.trans_lt hj))]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (nat2 hb))]

theorem R_endpoint (hb : 2 ≤ b) (hx : 0 ≤ x) (hq : q ≤ b)
    (hi : i ≤ j) (hj : j ≤ q) :
    R b x i ≤ R b x j ∨ R b x q ≤ R b x j := by
  rcases hj.eq_or_lt with rfl|hj
  · exact .inr le_rfl
  by_cases h : 1 ≤ ratio b x j
  · left
    apply monotoneOn_of_le_succ (f:=R b x) (s:=Set.Icc i j) Set.ordConnected_Icc ?_ ⟨le_rfl,hi⟩ ⟨hi,le_rfl⟩ hi
    intro k _ hk _
    change R b x k ≤ R b x (k+1)
    rw [R_succ]
    exact le_mul_of_one_le_right (R_pos hb hx (hk.2.trans (hj.le.trans hq))).le
      (h.trans (ratio_anti hb hx hk.2 (hj.trans_le hq)))
  right
  apply antitoneOn_of_succ_le (f:=R b x) (s:=Set.Icc j q) Set.ordConnected_Icc ?_ ⟨le_rfl,hj.le⟩ ⟨hj.le,le_rfl⟩ hj.le
  intro k _ hk hk'
  change R b x (k+1) ≤ R b x k
  rw [R_succ]
  exact mul_le_of_le_one_right (R_pos hb hx (hk.2.trans hq)).le
    ((ratio_anti hb hx hk.1 (lt_of_lt_of_le (show k < q from hk'.2) hq)).trans (le_of_not_ge h))


theorem no_marks (a : Bounds b x μ) (hq : q ≤ b) (hb : b ≤ q+1) (he : Even q)
    (hr : 1 ≤ R b x q) : Certificate b x μ := by
  have ha : Marks b ∅ (fun _ => q) := by constructor <;> simp
  refine ha.certify a le_rfl zero_le_one (fun S hs _ he' =>
    ha.easy a le_rfl zero_le_one hs ?_)
  have hv := hs.2
  have h : S.card ≤ q := by unfold Even at he he';omega
  rw [sub_zero,one_mul]
  rcases R_endpoint a.size a.nonneg hq (Nat.zero_le _) h with h|h
  · rwa [R_zero] at h
  exact hr.trans h

def Easy (b : ℕ) (x t : ℝ) (q : ℕ) := 1 ≤ (1-t) * R b x q

theorem easy_middle (a : Bounds b x μ) (ht : t ≤ 1) (hq : q ≤ b)
    (h₁ : Easy b x t i) (h₂ : Easy b x t q) (hi : i ≤ j) (hj : j ≤ q) :
    Easy b x t j := by
  rcases R_endpoint a.size a.nonneg hq hi hj with h|h
  · exact le_trans h₁ (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht))
  exact le_trans h₂ (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht))

def Reward (b : ℕ) (x t : ℝ) (μ : m.Partition) (q : ℕ) (L : Finset ℕ) :=
  ∑ l ∈ L, rate b x t μ q l * V b q

theorem top_only {L : Finset ℕ} (a : Bounds b x μ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hq : q ≤ b) (hb : b ≤ q+1) (he : Even q) (h₁ : Easy b x t 2)
    (h₂ : Easy b x t (q-2)) (hl : ∀ l ∈ L, 0 < l ∧ l ≤ q)
    (h : ∀ S, Valid b μ S → S.card = q →
      1 ≤ keep b x t L (unitRow b μ S) + Reward b x t μ q L) : Certificate b x μ := by
  have hm : Marks b L (fun _ => q) :=
    ⟨fun i hi => (hl i hi).1,fun i hi => (hl i hi).2,fun _ _ => hq⟩
  refine hm.certify a ht ht' fun S hs hp he' => ?_
  by_cases hj : S.card=q
  · refine le_trans (h S hs hj) (add_le_add_right ?_ _)
    rw [refund_apply]
    have hv := a.V_le hs
    rw [hj] at hv
    exact sum_le_sum fun l hl => mul_le_mul_of_nonneg_left hv
      (rate_nonneg a.nonneg ht (hm.le hl) _ _)
  have hv := hs.2
  unfold Even at he he'
  exact hm.easy a ht ht' hs
    (easy_middle a ht' (by omega) h₁ h₂ (by omega) (by omega))

end OrdinaryLieb.Spectral
