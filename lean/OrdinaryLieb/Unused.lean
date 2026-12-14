module
public import OrdinaryLieb.Reversal

/-! The contribution of the still unused labels, with all factors of
the unused population size accounted for before taking absolute values. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
variable {k m n h w : ℕ} {Λ : n.Partition} {ν : (m+1).Partition}

theorem avg_y (hl : m+1 ≤ n) (hp : paths ν Λ ≠ 0) :
    avg ν (y Λ hl ν) = avg ν (d Λ hl ν) - tr ν (J m) := by
  apply mul_left_cancel₀ (mass_pos hp).ne'
  rw [mul_sub,d,avg_mark]
  change down Λ ν * avg ν (mark Λ hl ν (fun _ => Y hl)) = _
  rw [avg_mark,Y,mul_sub,map_sub,← map_mul (incl hl),tr_compress]

theorem cond_interior (hl : m+1 ≤ n) (hp : paths ν Λ ≠ 0) :
    cond Λ (incl hl (P ν)) (interior hl) = (m+1:ℝ) * avg ν (d Λ hl ν) := by
  rw [cond_def,tr_incl_P,interior,mul_sum,map_sum,observed_total _ _ _ Cov.Z,d,
    mul_left_comm,inv_mul_cancel_left₀ (mass_pos hp).ne']

theorem Fy_restricted (hl : m+2 ≤ n) (hp : paths ν Λ ≠ 0) (hk : k ≤ n)
    (he : m+1+k = n) :
    Fy Λ hl ν = 2 * substate Λ (incl (prev hl) (P ν)) hk Fin.revPerm (C k) := by
  let p := incl (prev hl) (P ν)
  have ht : tr Λ p ≠ 0 := by unfold p; rw [tr_incl_P]; exact (mass_pos hp).ne'
  have hf : cond Λ p (C n) = (contentSum Λ:ℝ) := by
    rw [cond_def,tr_comm,tr_central Λ (C_comm _),tr_C,mul_left_comm,inv_mul_cancel₀ ht,mul_one]
  have hi : cond Λ p (incl (prev hl) (C (m+1))) = (contentSum ν:ℝ) := by
    rw [cond_def]
    unfold p
    rw [← map_mul (incl (prev hl)),tr_compress,tr_incl_P,tr_C,
      inv_mul_cancel_left₀ (mass_pos hp).ne']
  have hv := tr_Z ν (Fin.last m)
  rw [Nat.cast_succ] at hv
  rw [substate_def,← smul_eq_mul,← map_smul,placed_C (prev hl) hk he,
    map_sub,map_add,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    cond_interior _ hp,hf,hi,Fy,tr_Z,avg_y _ hp]
  unfold J
  linarith

theorem Fy_bound (a : Window Λ h w) (hl : m+2 ≤ n) (hp : paths ν Λ ≠ 0) :
    |Fy Λ hl ν| ≤ 2*(contentSum Λ:ℝ) + (m+1:ℝ) * (h - (m+1:ℝ)/h) := by
  let k := n-(m+1)
  have hk : k ≤ n := Nat.sub_le _ _
  have he : m+1+k = n := Nat.add_sub_of_le (prev hl)
  have ht : tr Λ (incl (prev hl) (P ν)) ≠ 0 := by rw [tr_incl_P]; exact (mass_pos hp).ne'
  have hq : Proj (incl (prev hl) (P ν)) := (P_proj _).map _
  rw [Fy_restricted hl hp hk he]
  apply substate_C_bound hq ht
  intro μ hμ
  have ha := a.unseen (path_inclusion hk hμ)
  rwa [show (n-k:ℝ) = (m+1:ℝ) by
    rw [← Nat.cast_sub hk, show n-k=m+1 by omega,Nat.cast_succ]] at ha

end OrdinaryLieb.Exchange
