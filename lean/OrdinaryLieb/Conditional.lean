module
public import OrdinaryLieb.Observed

/-! Normalized conditional traces, with value zero for a null branch.
Products by the branch mass always recover the unconditional trace. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
variable {m n : ℕ}
variable (Λ : n.Partition)

theorem tr_sandwich {p : A n} (hp : Proj p) (x : A n) :
    tr Λ (p*x*p) = tr Λ (p*x) := by
  rw [tr_comm,← mul_assoc,hp.square]

theorem tr_P_nonneg {p : A n} (hp : Proj p) : 0 ≤ tr Λ p := by
  apply nonneg_of_mul_nonneg_right _ (pl_pos Λ)
  rw [← reg_P_mul]
  exact reg_cross_nonneg (P_proj _) hp

theorem tr_null {p : A n} (hp : Proj p) (he : tr Λ p = 0) (x : A n) :
    tr Λ (p*x) = 0 := by
  have h : P Λ * p = 0 := cross_zero (P_proj _) hp (by rw [reg_P_mul,he,mul_zero])
  apply mul_left_cancel₀ (pl_pos Λ).ne'
  rw [← reg_P_mul,← mul_assoc,h,zero_mul,map_zero,mul_zero]

theorem tr_compress_aux (h : m ≤ n) (ν : m.Partition) (x : A m) (y : A n)
    (hy : ∀ z, Commute y (incl h z)) :
    tr Λ (incl h (P ν * x) * y) = tr Λ (incl h (P ν) * y) * tr ν x := by
  apply mul_left_cancel₀ (pl_pos Λ).ne'
  rw [tr_comm Λ _ y, tr_comm Λ (incl h (P ν)) y,← mul_assoc,← reg_P_mul,← reg_P_mul,
    ← mul_assoc,← mul_assoc]
  exact compress h ν x _ (fun z => (P_comm _ _).mul_left (hy z))

theorem tr_cond_cs {p : A n} (hp : Proj p) {x : A n} (hx : dag x = x) :
    tr Λ (p * x)^2 ≤ tr Λ p * tr Λ (p * (x*x)) := by
  have h := reg_moment ((P_proj Λ).mul hp (P_comm _ _)) hx
  rw [mul_assoc, mul_assoc (P Λ) p, reg_P_mul,reg_P_mul,reg_P_mul] at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (pl_pos Λ))
  nlinarith only [h]

def cond (p : A n) : A n →ₗ[ℝ] ℝ :=
  (tr Λ p)⁻¹ • ((tr Λ).comp (LinearMap.mul ℝ _ p))

theorem cond_def (p x : A n) : cond Λ p x = (tr Λ p)⁻¹ * tr Λ (p*x) := rfl

theorem tr_cond {p : A n} (hp : Proj p) (x : A n) :
    tr Λ p * cond Λ p x = tr Λ (p*x) := by
  rw [cond_def]
  by_cases ht : tr Λ p = 0
  · rw [ht,zero_mul,tr_null Λ hp ht]
  rw [mul_inv_cancel_left₀ ht]

theorem cond_one {p : A n} (ht : tr Λ p ≠ 0) : cond Λ p 1 = 1 := by
  rw [cond_def,mul_one,inv_mul_cancel₀ ht]

theorem cond_proj {p q : A n} (hp : Proj p) (hq : Proj q) : 0 ≤ cond Λ p q := by
  rw [cond_def]
  apply mul_nonneg (inv_nonneg.mpr (tr_P_nonneg Λ hp))
  apply nonneg_of_mul_nonneg_right _ (pl_pos Λ)
  rw [← reg_P_mul, ← mul_assoc]
  exact reg_cross_nonneg ((P_proj Λ).mul hp (P_comm _ _)) hq

theorem cond_variance {p : A n} (hp : Proj p) {x : A n} (hx : dag x = x) :
    (cond Λ p x)^2 ≤ cond Λ p (x*x) := by
  have h := tr_cond_cs Λ hp hx
  rw [cond_def, cond_def, mul_pow]
  by_cases he : tr Λ p = 0
  · simp [he]
  have hi := inv_nonneg.mpr (tr_P_nonneg Λ hp)
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg (tr Λ p)⁻¹)).trans_eq ?_
  field_simp

theorem cond_left {p x : A n} {t : ℝ} (he : p*x = t • p) (y : A n) :
    cond Λ p (x*y) = t * cond Λ p y := by
  rw [cond_def,← mul_assoc,he,smul_mul_assoc,map_smul,smul_eq_mul,cond_def,mul_left_comm]

theorem cond_right {p x : A n} {t : ℝ} (he : x*p = t • p) (y : A n) :
    cond Λ p (y*x) = t * cond Λ p y := by
  rw [cond_def,← mul_assoc,tr_comm,← mul_assoc,he,smul_mul_assoc,map_smul,smul_eq_mul,
    cond_def,mul_left_comm]

def tagE (h : m+1 ≤ n) (ρ : m.Partition) (ν : (m+1).Partition) := incl h (E ρ ν)

theorem tag_proj (h : m+1 ≤ n) (ρ : m.Partition) (ν : (m+1).Partition) :
    Proj (tagE h ρ ν) := (E_proj ρ ν).map _

theorem tag_tr (h : m+1 ≤ n) (ρ : m.Partition) (ν : (m+1).Partition) :
    tr Λ (tagE h ρ ν) = down Λ ν * down ν ρ := by
  rw [tagE,E,tr_compress,nextAlg,tr_incl_P]

def observe (h : m+1 ≤ n) (ν : (m+1).Partition) (x : A n) (ρ : m.Partition) :=
  cond Λ (tagE h ρ ν) x

theorem tag_mul (h : m+1 ≤ n) (ρ : m.Partition) (ν : (m+1).Partition) (x : A n) :
    down Λ ν * down ν ρ * observe Λ h ν x ρ = tr Λ (tagE h ρ ν * x) := by
  rw [← tag_tr Λ h,observe,tr_cond Λ (tag_proj _ _ _)]

theorem tag_J (h : m+1 ≤ n) (ρ : m.Partition) (ν : (m+1).Partition) :
    tagE h ρ ν * incl h (J m) = c ρ ν • tagE h ρ ν := by
  rw [tagE,← map_mul,E_J,map_smul]

theorem J_tag (h : m+1 ≤ n) (ρ : m.Partition) (ν : (m+1).Partition) :
    incl h (J m) * tagE h ρ ν = c ρ ν • tagE h ρ ν := by
  rw [tagE,← map_mul,J_E,map_smul]

end OrdinaryLieb.Exchange
