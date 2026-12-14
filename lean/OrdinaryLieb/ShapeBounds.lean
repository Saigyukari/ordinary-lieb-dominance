module
public import OrdinaryLieb.RowSums

/-! Content and size inequalities in a rectangular window. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Young
open Finset YoungDiagram Rows
variable {m n h w : ℕ} {Λ : n.Partition} {ν : m.Partition}

theorem path_inclusion (hl : m ≤ n) (hp : paths ν Λ ≠ 0) :
    ofPartition ν ≤ ofPartition Λ := by
  induction hl with
  | refl =>
    rw [paths_self] at hp
    by_cases he : ν = Λ
    · rw [he]
    exact (hp (ite_eq_right he)).elim
  | @step k hk ih =>
    rw [paths_step ν Λ hk] at hp
    obtain ⟨τ,hτ,ht⟩ := exists_ne_zero_of_sum_ne_zero hp
    exact (ih ht).trans (mem_parents.mp hτ)

/-- Inclusion between the square and the outer rectangle. Width may be padded. -/
structure Window (Λ : n.Partition) (h w : ℕ) : Prop where
  pos : 0 < h
  height : (ofPartition Λ).colLen 0 ≤ h
  width : (ofPartition Λ).rowLen 0 ≤ w
  core : ∀ i, i < h → h ≤ (ofPartition Λ).rowLen i

theorem Window.hw (a : Window Λ h w) : h ≤ w := (a.core 0 a.pos).trans a.width

theorem Window.size (a : Window Λ h w) : h^2 ≤ n ∧ n ≤ h*w := by
  have he := (ofPartition Λ).card_eq_sum_range_rowLen a.height
  rw [card_ofPartition] at he
  rw [he]
  constructor
  · simpa [sq] using sum_le_sum (s := range h) (fun i hi => a.core i (mem_range.mp hi))
  · simpa using sum_le_sum (s := range h) (fun i _ =>
      ((ofPartition Λ).rowLen_anti 0 i (Nat.zero_le _)).trans a.width)

def rows (Λ : n.Partition) (i : ℕ) : ℝ := (ofPartition Λ).rowLen i

theorem area_rows (hl : (ofPartition Λ).colLen 0 ≤ h) :
    area h (rows Λ) = (n:ℝ) := by
  unfold area rows
  rw [← Nat.cast_sum,← card_eq_sum_range_rowLen _ hl,card_ofPartition]

theorem sum_contents (i l : ℕ) :
    2 * (∑ j ∈ range l, (cellContent (i,j):ℝ)) = (l:ℝ) * (l-1-2*i) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ,mul_add,ih,cellContent_def]
    push_cast
    ring

theorem moment_rows (hl : (ofPartition Λ).colLen 0 ≤ h) :
    moment h (rows Λ) = 2 * (contentSum Λ:ℝ) := by
  rw [moment, contentSum, Int.cast_sum,sum_cells_eq_sum_range _ hl,mul_sum]
  exact sum_congr rfl fun i _ => (sum_contents i _).symm

theorem rows_anti (Λ : n.Partition) (i j : ℕ) (he : i < j) :
    rows Λ j ≤ rows Λ i :=
  Nat.cast_le.mpr ((ofPartition Λ).rowLen_anti i j he.le)

theorem content_lower (hl : (ofPartition Λ).colLen 0 ≤ h) :
    (n:ℝ)^2 ≤ h * (2 * (contentSum Λ:ℝ) + h * n) := by
  rw [← moment_rows hl,← area_rows hl]
  exact minimum (fun i j hi _ => rows_anti Λ i j hi)

theorem Window.unseen (a : Window Λ h w) (hl : ofPartition ν ≤ ofPartition Λ) :
    |2 * (contentSum ν:ℝ)| ≤ 2 * (contentSum Λ:ℝ) + (n-m:ℝ) * (h - (n-m:ℝ)/h) := by
  let r := fun i => rows Λ i - rows ν i
  have hr (i : ℕ) (_ : i < h) : 0 ≤ r i :=
    sub_nonneg.mpr (Nat.cast_le.mpr (le_iff_forall_rowLen_le.mp hl i))
  have hu (i : ℕ) (_ : i < h) : 0 ≤ rows ν i := Nat.cast_nonneg _
  have he (i : ℕ) : r i + rows ν i = rows Λ i := sub_add_cancel _ _
  have hv := (colLen_le_of_le hl 0).trans a.height
  have ha : area h r = (n-m:ℝ) := by
    simp only [r,area,sum_sub_distrib]
    exact congrArg₂ (· - ·) (area_rows a.height) (area_rows hv)
  have hd := skew_abs hr hu (fun i j hi _ => by rw [he,he]; exact rows_anti _ i j hi)
    (fun j hj => by rw [he]; exact Nat.cast_le.mpr (a.core _ hj))
    (fun i j hi _ => rows_anti _ i j hi) a.pos
  rw [funext he,ha,moment_rows hv,moment_rows a.height] at hd
  exact hd

end OrdinaryLieb.Young
