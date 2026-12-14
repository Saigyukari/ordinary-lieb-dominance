module
public import OrdinaryLieb.CoarseReward

/-! One exact arithmetic inequality at the initial width propagates to every larger width of that parity. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d : ℕ} {x t : ℝ} {μ : m.Partition} {S : Finset ℕ}


variable {w : ℕ}

def Funded (b d i w : ℕ) (x t : ℝ) :=
  1 ≤ ∑ j ∈ Ico i (i+w), coarse b d j x t

theorem regular_width (hd : d ≤ 1) (hi : d ≤ i) (hw : i+w ≤ b)
    (ht : 0 ≤ t) (ht' : t ≤ 3/4 ∨ t ≤ 9/10 ∧ 2*(x+2) ≤ b)
    (he : Even (b-d)) (hr : Easy b x t (b-(d+2))) (hf : Funded b d i w x t) :
    Uniform b x := by
  intro m μ a
  have hm (j : ℕ) (hj : j ∈ Ico i (i+w)) : d ≤ j ∧ j < b :=
    ⟨hi.trans (mem_Ico.mp hj).1,(mem_Ico.mp hj).2.trans_le hw⟩
  have hu : t ≤ 1 := by rcases ht' with h|⟨h,_⟩ <;> linarith
  rw [← Nat.sub_sub] at hr
  refine top_only a ht hu (Nat.sub_le _ _) (by omega) he (easy_two a ht') hr
    (distance_marks hm) fun S hs _ => ?_
  have hk := keep_nonneg (fun _ hl => (distance_marks hm _ hl).2.trans (Nat.sub_le ..))
    a.nonneg ht hu (a.row_pos hs)
  exact (le_trans hf (a.coarse_sum hd hm ht)).trans (le_add_of_nonneg_left hk)

theorem regular_from (hb : 10 ≤ b) (hd : d ≤ 1) (hi : d ≤ i) (hw : i+w ≤ b)
    (hx : 0 ≤ x) (hh : 2*x ≤ b+10) (hj : x+d ≤ i) (ht : 0 ≤ t)
    (ht' : t ≤ 3/4 ∨ t ≤ 9/10 ∧ 2*(x+2) ≤ b)
    (hr : Easy b x t (b-(d+2))) (hf : Funded b d i w x t)
    (hn : b ≤ n) (he : Even (n-d)) : Uniform n x := by
  have hu : t ≤ 1 := by rcases ht' with h|⟨h,_⟩ <;> linarith
  refine regular_width (x:=x) (i:=i) (w:=w) hd hi (hw.trans hn) ht ?_ he ?_ ?_
  · exact ht'.imp id fun h => ⟨h.1,h.2.trans (by exact_mod_cast hn)⟩
  · exact le_trans hr (mul_le_mul_of_nonneg_left
      (grow_tail hb (by omega) (by omega) hx hh hn) (sub_nonneg.mpr hu))
  refine le_trans hf (sum_le_sum fun j hj' => ?_)
  have h := mem_Ico.mp hj'
  exact coarse_le (by omega) hd (by omega) hn hx ht (hj.trans (by exact_mod_cast h.1))

end OrdinaryLieb.Spectral
