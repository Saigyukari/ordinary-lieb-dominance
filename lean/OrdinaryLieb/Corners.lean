module
public import OrdinaryLieb.AxialMoments
public import TauCeti.Combinatorics.Young.Addable

/-! The two sets of corner contents and the reciprocal distance relations. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young YoungDiagram
variable {m n : ℕ}

theorem c_left {ρ τ : m.Partition} {ν : (m+1).Partition}
    (hρ : ρ ∈ parents ν) (hτ : τ ∈ parents ν)
    (he : c ρ ν = c τ ν) : ρ = τ := by
  obtain ⟨i,hi,hi',ei⟩ := has_content hρ
  obtain ⟨j,hj,hj',ej⟩ := has_content hτ
  rw [ei,ej] at he
  have e : cellContent i = cellContent j := by exact_mod_cast he
  rw [cellContent_def,cellContent_def] at e
  have h : i = j := by
    rcases le_total i.1 j.1 with h | h
    · exact (hi.eq_of_le hj.mem (Prod.mk_le_mk.mpr ⟨h,by omega⟩)).symm
    exact hj.eq_of_le hi.mem (Prod.mk_le_mk.mpr ⟨h,by omega⟩)
  exact ofPartition_injective (by rw [← hi',← hj',h])

theorem addr {ν : m.Partition} {μ : (m+1).Partition} (h : μ ∈ children ν) :
    ∃ a, (ofPartition ν).IsAddable a ∧ (ofPartition ν).addCell a = ofPartition μ ∧
      c ν μ = (cellContent a : ℝ) := by
  obtain ⟨a,ha,he,e⟩ := has_content (mem_parents.mpr (mem_children.mp h))
  exact ⟨a,he ▸ ha.isAddable_erase, by rw [← he,ha.addCell_erase],e⟩

theorem c_right {ν : m.Partition} {μ τ : (m+1).Partition}
    (hμ : μ ∈ children ν) (hτ : τ ∈ children ν) (he : c ν μ = c ν τ) : μ = τ := by
  obtain ⟨i,hi,hi',ei⟩ := addr hμ
  obtain ⟨j,hj,hj',ej⟩ := addr hτ
  rw [ei,ej] at he
  have h : i = j := injOn_cellContent _ hi hj (by exact_mod_cast he)
  exact ofPartition_injective (by rw [← hi',← hj',h])

theorem conj_trace {x : A n} (g : SG n) (hg : Commute x (U g)) (y : A n) :
    reg (x * (U g * y * U g⁻¹)) = reg (x*y) := by
  rw [← mul_assoc,← mul_assoc,hg.eq,mul_assoc (U g),reg_conj]

theorem reg_T_equal {m : ℕ} {x : A (m+1)}
    (h : ∀ z, Commute x (nextAlg z)) (i j : Fin m) :
    reg (x * T i.castSucc (Fin.last m)) = reg (x * T j.castSucc (Fin.last m)) := by
  let g := extend (Nat.le_succ m) (swap i j)
  have hx : Commute x (U g) := by
    change Commute x (U (extend (Nat.le_succ m) (swap i j)))
    rw [← incl_U]; exact h _
  have hi : g i.castSucc = j.castSucc := by
    change extend _ _ (i.castLE (Nat.le_succ m)) = _
    rw [extend_in,swap_apply_left]
    rfl
  have hl : g (Fin.last m) = Fin.last m := ext_last _
  rw [← conj_trace g hx, U_T, hi, hl, mul_assoc, ← map_mul,
    mul_inv_cancel,map_one,mul_one]

theorem sum_last_T (m : ℕ) :
    ∑ i : Fin m, T i.castSucc (Fin.last m) = J m := by
  rw [J,Z,Fin.sum_univ_castSucc,T_diag,add_zero]
  exact sum_congr rfl fun _ _ => T_comm _ _

theorem reg_J (x : A (m+2)) (h : ∀ z, Commute x (nextAlg z)) :
    reg (x * J (m+1)) = (m+1 : ℝ) * reg (x * s m) := by
  have hs : T (Fin.last m).castSucc (Fin.last (m+1)) = s m := T_swap (Fin.castSucc_ne_last _)
  rw [← sum_last_T,mul_sum,map_sum]
  simp_rw [fun i => reg_T_equal h i (Fin.last m),hs,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

theorem sum_D_parents (ν : (m+1).Partition) (μ : (m+2).Partition) :
    ∑ ρ ∈ parents ν, D ρ ν μ = E ν μ := by
  simp only [D_eq,← mul_sum, ← map_sum,sum_parents]
  rfl

theorem axial_balance {ν : (m+1).Partition} {μ : (m+2).Partition}
    (h : μ ∈ children ν) : ∑ ρ ∈ parents ν, ell ρ ν * K ρ ν μ = c ν μ := by
  have e := reg_J (E ν μ) (E_comm _ _)
  rw [E_J,map_smul,smul_eq_mul] at e
  have ee : reg (E ν μ * s m) = ∑ ρ ∈ parents ν, K ρ ν μ * reg (D ρ ν μ) := by
    rw [← sum_D_parents ν μ,sum_mul,map_sum]
    exact sum_congr rfl fun _ _ => D_s _ _ _
  have hn := reg_E_pos (mem_parents.mpr (mem_children.mp h))
  apply mul_right_cancel₀ hn.ne'
  rw [e,ee,mul_sum,sum_mul]
  apply sum_congr rfl
  intro ρ _
  rw [ell,reg_D,reg_E]
  ring

theorem children_total (ν : m.Partition) :
    ∑ μ ∈ children ν, up ν μ = 1 := by
  rw [← up_total (Nat.le_succ m) ν]
  apply sum_subset (subset_univ _)
  intro μ _ h
  rw [up,paths_one,ite_eq_right (by simpa using h),Nat.cast_zero,mul_zero,zero_div]

theorem ell_total (ν : (m+1).Partition) :
    ∑ ρ ∈ parents ν, ell ρ ν = (m+1:ℝ) := by
  simp only [ell,← mul_sum]
  have he : ∑ ρ ∈ parents ν, down ν ρ = 1 := by
    rw [← down_total (Nat.le_succ m) ν]
    apply sum_subset (subset_univ _)
    intro ρ _ hρ
    rw [down,paths_one,ite_eq_right hρ,Nat.cast_zero,mul_zero,zero_div]
  rw [he,mul_one]

end OrdinaryLieb.Exchange
