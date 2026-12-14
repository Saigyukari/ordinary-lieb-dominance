module
public import OrdinaryLieb.Relabel

/-! Variance of a sum of projections for all possible choices of the
marked label. In particular the cross term is an actual two-label trace. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
variable {m n : ℕ}

theorem unseen_step (h : m+1 ≤ n) :
    unseen (prev h) = insert (marked h) (unseen h) := by
  ext i
  rw [mem_insert,mem_unseen,mem_unseen,Fin.ext_iff,val_marked]
  omega

theorem aggregate_dag (h : m+1 ≤ n) {x : A (m+1)} (hx : dag x = x) :
    dag (aggregate h x) = aggregate h x := by simp only [aggregate,map_sum,moved_dag,hx]

theorem aggregate_filter (h : m+1 ≤ n) (ρ : m.Partition) (ν : (m+1).Partition) :
    incl (prev h) (P ρ) * aggregate h (E ρ ν) = aggregate h (E ρ ν) := by
  rw [aggregate,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hs := Fixes.swap (i := marked h) (j := i) (show m ≤ (marked h).val from le_rfl)
    ((mem_unseen _ _).mp hi)
  rw [moved,← mul_assoc,← mul_assoc,(hs.comm (prev h) (P ρ)).eq,mul_assoc _ _ (incl h (E ρ ν)),
    ← incl_prev h,← map_mul,next_E]

variable (Λ : n.Partition)

theorem tr_aggregate_aux (h : m+1 ≤ n) (x : A (m+1)) (y : A n)
    (hy : ∀ g, Fixes m g → Commute y (U g)) :
    tr Λ (y * aggregate h x) = (n-m:ℝ) * tr Λ (y * incl h x) := by
  rw [aggregate,mul_sum,map_sum]
  have he (i : Fin n) (hi : m ≤ i.val) :
      tr Λ (y * moved h x i) = tr Λ (y * moved h x (marked h)) := by
    have ht := Fixes.swap (i := i) (j := marked h) hi (show m ≤ (marked h).val from le_rfl)
    exact tr_transport Λ _ _ _ _ (hy _ ht) (by rw [moved_cov h x ht hi,swap_apply_left])
  rw [sum_tail _ (i := marked h) he,moved_base]

theorem tr_aggregate (h : m+1 ≤ n) (x : A (m+1)) :
    tr Λ (aggregate h x) = (n-m:ℝ) * tr Λ (incl h x) := by
  simpa only [one_mul] using tr_aggregate_aux Λ h x 1 (fun _ _ => Commute.one_left _)

theorem tr_aggregate_pair (h : m+2 ≤ n) {x : A (m+1)} (hx : Proj x) :
    tr Λ (incl (prev h) x * aggregate (prev h) x) =
      tr Λ (incl (prev h) x) + (n-(m+1):ℝ) *
        tr Λ (incl (prev h) x * (incl h (s m) * incl (prev h) x * incl h (s m))) := by
  have he (i : Fin n) (hi : m+1 ≤ i.val) :
      tr Λ (incl (prev h) x * moved (prev h) x i) =
      tr Λ (incl (prev h) x * moved (prev h) x (marked h)) := by
    have ht := Fixes.swap (i := i) (j := marked h) hi (show m+1 ≤ (marked h).val from le_rfl)
    have ht' : Fixes m (swap i (marked h)) :=
      Fixes.swap (Nat.le_of_succ_le hi) (Nat.le_succ _)
    exact tr_transport Λ _ _ _ _ (ht.comm _ _) (by
      rw [moved_cov (prev h) x ht' (Nat.le_of_succ_le hi),swap_apply_left])
  have hn : marked (prev h) ∉ unseen (prev h) := by rw [mem_unseen,val_marked]; omega
  rw [aggregate,unseen_step (prev h),sum_insert hn,moved_base,mul_add,← map_mul,hx.square,
    map_add,mul_sum,map_sum,sum_tail _ (i := marked h) he,Nat.cast_add,Nat.cast_one,
    moved,incl_s,T_swap (by intro he; have := congrArg Fin.val he; simp only [val_marked] at this; omega)]

theorem tr_aggregate_sq (h : m+2 ≤ n) {x : A (m+1)} (hx : Proj x) :
    tr Λ (aggregate (prev h) x * aggregate (prev h) x) =
      (n-m:ℝ) * (tr Λ (incl (prev h) x) + (n-(m+1):ℝ) *
        tr Λ (incl (prev h) x * (incl h (s m) * incl (prev h) x * incl h (s m)))) := by
  rw [tr_aggregate_aux Λ _ _ _ (fun _ hg => aggregate_comm _ _ hg),tr_comm,
    tr_aggregate_pair Λ h hx]

theorem tr_rate_bound (h : m+2 ≤ n) (ρ : m.Partition) (ν : (m+1).Partition) :
    ((n-m:ℝ) * tr Λ (tagE (prev h) ρ ν))^2 ≤ down Λ ρ *
      ((n-m:ℝ) * (tr Λ (tagE (prev h) ρ ν) + (n-(m+1):ℝ) *
        tr Λ (tagE (prev h) ρ ν * (incl h (s m) * tagE (prev h) ρ ν * incl h (s m))))) := by
  have ht : Proj (incl (prev (prev h)) (P ρ)) := (P_proj ρ).map _
  have e := tr_cond_cs Λ ht (aggregate_dag (prev h) (E_proj ρ ν).self)
  rw [aggregate_filter,← mul_assoc,aggregate_filter,tr_incl_P,tr_aggregate,
    tr_aggregate_sq Λ h (E_proj _ _)] at e
  exact e

end OrdinaryLieb.Exchange
