module
public import OrdinaryLieb.SubdiagramCount

/-! A product bound on the two-color sum, with the dimensions
cancelled by hook-content. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Colors
open YoungDiagram Finset Young Real
variable {h n w : ℕ} {Λ : n.Partition}

def raw (h : ℕ) (c : ℕ × ℕ) : ℝ := (h:ℝ)+(cellContent c:ℝ)
def bill (h : ℕ) (α : YoungDiagram) := ∑ c ∈ α.cells, log (raw h c)
def price (Λ : n.Partition) (h w : ℕ) :=
  log ((h+w).choose h:ℝ) - log (n.factorial:ℝ) - n*log 2 + 2 * bill h (ofPartition Λ)

theorem ht_cell (v : Window Λ h w) {c : ℕ × ℕ} (hc : c ∈ (ofPartition Λ).cells) :
    c.1 < h :=
  lt_of_lt_of_le (mem_iff_lt_colLen.mp ((mem_cells _).mp hc))
    (((ofPartition Λ).colLen_anti 0 _ (Nat.zero_le _)).trans v.height)

theorem raw_pos (v : Window Λ h w) {c : ℕ × ℕ} (hc : c ∈ (ofPartition Λ).cells) :
    0 < raw h c := by
  rw [raw,cellContent_def]
  push_cast
  linarith [show (c.1:ℝ) < h by exact_mod_cast ht_cell v hc,Nat.cast_nonneg c.2 (α := ℝ)]

theorem hook_product (v : Window Λ h w) :
    (dimension h (ofPartition Λ):ℝ)*n.factorial =
      degree Λ*exp (bill h (ofPartition Λ)) := by
  have hh := hook_degree Λ
  rw [X_one] at hh
  have he : degree Λ*∏ c ∈ (ofPartition Λ).cells, (ofPartition Λ).hookLength c =
      n.factorial := by exact_mod_cast hh
  rw [bill,exp_sum,prod_congr rfl (fun c hc => exp_log (raw_pos v hc))]
  have hn : (dimension h (ofPartition Λ))*n.factorial = degree Λ *
      ∏ c ∈ (ofPartition Λ).cells, (h+c.2-c.1) := by
    rw [← he,← TauCeti.weylDimension_weightOfShape_mul_prod_hookLength v.height]
    unfold dimension
    ring
  have hr := congrArg (Nat.cast (R := ℝ)) hn
  push_cast at hr
  rw [hr]
  congr 1
  refine prod_congr rfl fun c hc => ?_
  rw [Nat.cast_sub (show c.1 ≤ h+c.2 by have := ht_cell v hc; omega),raw,cellContent_def]
  push_cast
  ring

theorem price_upper (v : Window Λ h w) :
    coloredReturns (S Λ) (1/2) 2 ≤ exp (price Λ h w) := by
  have hd : 0 < (degree Λ : ℝ) := Nat.cast_pos.mpr (degree_pos Λ)
  have hp : 0 < (n.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hc : 0 < ((h+w).choose h:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hs : (∑ m ∈ range (n+1), (multiplicities Λ m (n-m):ℝ)) ≤
      ((h+w).choose h:ℝ)*(dimension h (ofPartition Λ):ℝ)^2 := by
    exact_mod_cast multiplicities_le v
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^n)
  rw [counted,price,exp_add,exp_sub,exp_sub,exp_log hc,exp_log hp,exp_natCast_mul,exp_log
    (by norm_num : (0:ℝ)<2),show (2:ℝ)*bill h (ofPartition Λ) =
      bill h (ofPartition Λ) + bill h (ofPartition Λ) by ring,exp_add]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hp.le)
    (sq_nonneg _)).trans (le_of_eq ?_)
  have he := congrArg (fun x : ℝ => x^2) (hook_product v)
  field_simp
  linear_combination he

end OrdinaryLieb.Colors
