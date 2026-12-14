module
public import OrdinaryLieb.Conditional

/-! A transposition transports a marked observable between the two
newest labels. Conditional tracing turns this into an inverse axial
distance coefficient for the Plancherel step. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
variable {m n : ℕ}

abbrev prev (h : m+1 ≤ n) : m ≤ n := Nat.le_of_succ_le h

theorem incl_prev (h : m+1 ≤ n) (x : A m) :
    incl h (nextAlg x) = incl (prev h) x := by rw [nextAlg,incl_comp]

theorem incl_s (h : m+2 ≤ n) : incl h (s m) = T (marked (prev h)) (marked h) := by
  rw [s,← T_swap (Fin.castSucc_ne_last (Fin.last m)),incl_T]
  rfl

theorem tag_invariant (h : m+2 ≤ n) {f : Fin n → A n} (hf : Cov f) :
    ∀ z : A (m+1), Commute (f (marked h)) (incl (prev h) z) :=
  hf.outside _ le_rfl

variable (Λ : n.Partition)

theorem tr_D_mark (h : m+2 ≤ n) (ρ : m.Partition) (ν : (m+1).Partition)
    (μ : (m+2).Partition) {y : A n} (hy : ∀ z, Commute y (incl (prev h) z)) :
    tr Λ (incl h (D ρ ν μ) * y) = down ν ρ * tr Λ (tagE h ν μ * y) := by
  have ht : ∀ z, Commute (y * incl h (P μ)) (incl (prev h) z) := by
    intro z
    apply (hy z).mul_left
    rw [← incl_prev h]
    exact (P_comm _ _).map _
  rw [D_eq, E,map_mul (incl h),incl_prev,mul_assoc,tr_comm Λ (incl h (P μ)),
    mul_assoc,tr_compress_aux Λ _ ν _ _ ht,nextAlg,tr_incl_P,mul_comm _ (down ν ρ),
    tagE,E,map_mul (incl h),incl_prev,mul_assoc,tr_comm Λ (incl h (P μ)),mul_assoc]

theorem tr_s_mark (h : m+2 ≤ n) (ρ : m.Partition) (ν : (m+1).Partition)
    {y : A n} (hy : ∀ z, Commute y (incl (prev h) z)) :
    tr Λ (tagE (prev h) ρ ν * (incl h (s m) * y)) =
      down ν ρ * ∑ μ ∈ children ν, tr Λ (tagE h ν μ * y) * K ρ ν μ := by
  let p := tagE (prev h) ρ ν
  have he : p * incl h (s m) * p =
      ∑ μ ∈ children ν, K ρ ν μ • incl h (D ρ ν μ) := by
    dsimp only [p,tagE]
    rw [← incl_prev h,← map_mul,← map_mul,sandwich_E,map_sum]
    simp only [map_smul]
  have hc : Commute y p := hy _
  rw [← tr_sandwich Λ (tag_proj (prev h) ρ ν)]
  change tr Λ (p * (incl h (s m) * y) * p) = _
  rw [← mul_assoc,mul_assoc _ y,hc.eq,← mul_assoc,he,sum_mul,map_sum,mul_sum]
  apply sum_congr rfl
  intro μ _
  rw [smul_mul_assoc,map_smul,smul_eq_mul,tr_D_mark Λ h ρ ν μ hy]
  ring

theorem exchange_outside (h : m+1 ≤ n) {i : Fin n} (hi : m+1 ≤ i.val)
    (x : A (m+1)) {f : Fin n → A n} (hf : Cov f) :
    tr Λ (incl h x * (f (marked h) * Y h)) =
      (n-(m+1):ℝ) * tr Λ (incl h x * (T (marked h) i * f i)) := by
  have hne (j : Fin n) (hj : m+1 ≤ j.val) : marked h ≠ j := by
    intro he; rw [← he,val_marked] at hj; omega
  have e (j : Fin n) (hj : m+1 ≤ j.val) :
      tr Λ (incl h x * (f (marked h) * T (marked h) j)) =
        tr Λ (incl h x * (f (marked h) * T (marked h) i)) := by
    by_cases hji : j = i
    · rw [hji]
    have hc := (T_beyond h _ _ hj hi x).symm
    rw [T_swap hji] at hc
    apply tr_transport Λ _ _ _ _ hc
    rw [← mul_assoc,hf,mul_assoc,U_T,swap_apply_left,
      swap_apply_of_ne_of_ne (hne j hj) (hne i hi),mul_assoc]
  have he : T (marked h) i * f i = f (marked h) * T (marked h) i := by
    rw [T_swap (hne i hi),hf,swap_apply_right]
  rw [Y_sum,mul_sum,mul_sum,map_sum,he,sum_tail h (i := i) e,Nat.cast_add,Nat.cast_one]

theorem transport (h : m+2 ≤ n) (ρ : m.Partition) (ν : (m+1).Partition)
    {f : Fin n → A n} (hf : Cov f) :
    tr Λ (tagE (prev h) ρ ν * (f (marked (prev h)) * Y (prev h))) =
    (n-(m+1):ℝ) * (down ν ρ *
      ∑ μ ∈ children ν, tr Λ (tagE h ν μ * f (marked h)) * K ρ ν μ) := by
  rw [tagE,exchange_outside Λ _ (i := marked h) le_rfl _ hf,← incl_s h,← tr_s_mark Λ h _ _
    (tag_invariant h hf)]
  rfl

end OrdinaryLieb.Exchange
