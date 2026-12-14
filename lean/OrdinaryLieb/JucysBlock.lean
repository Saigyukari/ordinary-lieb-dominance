module
public import OrdinaryLieb.StripLines
public import OrdinaryLieb.Adjacent
public import OrdinaryLieb.ShapeBounds

/-! The product of consecutive Jucys--Murphy factors by endpoint spectral
calculus. Splitting a block gives a product without any choice of paths. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young YoungDiagram
open scoped Classical
variable {l m n : ℕ} {α : l.Partition} {μ : m.Partition} {ν : n.Partition}

def skew (μ : m.Partition) (ν : n.Partition) :=
  (ofPartition ν).cells \ (ofPartition μ).cells

def charPoly (μ : m.Partition) (ν : n.Partition) (t : ℝ) : ℝ :=
  ∏ b ∈ skew μ ν, (t - (cellContent b:ℝ))

def jm (h : m ≤ n) (t : ℝ) : A n :=
  ∑ ν : n.Partition, ∑ μ : m.Partition, charPoly μ ν t • (P ν * incl h (P μ))

theorem skew_union (hl : ofPartition α ≤ ofPartition μ)
    (hr : ofPartition μ ≤ ofPartition ν) :
    skew μ ν ∪ skew α μ = skew α ν :=
  sdiff_union_sdiff_cancel hr hl

theorem charPoly_comp (hl : ofPartition α ≤ ofPartition μ)
    (hr : ofPartition μ ≤ ofPartition ν) (t : ℝ) :
    charPoly μ ν t * charPoly α μ t = charPoly α ν t := by
  rw [charPoly,charPoly,charPoly,← skew_union hl hr,prod_union]
  exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1

theorem jm_fixed (h : m ≤ n) (t : ℝ) : Fixed h (jm h t) :=
  fun _ => Commute.sum_left _ _ _ fun _ _ => Commute.sum_left _ _ _ fun _ _ =>
    ((P_comm _ _).mul_left ((P_comm _ _).map _)).smul_left _

theorem jm_dag (h : m ≤ n) (t : ℝ) : dag (jm h t) = jm h t := by
  unfold jm
  simp only [map_sum,map_smul,dag_mul,dag_incl,dag_P,← (P_comm _ _).eq]

theorem jm_scalar (h : m ≤ n) (μ : m.Partition) (ν : n.Partition) (t : ℝ) :
    P ν * jm h t * incl h (P μ) = charPoly μ ν t • (P ν * incl h (P μ)) := by
  rw [jm,mul_sum,sum_mul,sum_eq_single ν]
  · rw [mul_sum,sum_mul,sum_eq_single μ]
    · rw [mul_smul_comm,← mul_assoc,P_sq,smul_mul_assoc,mul_assoc,← map_mul,P_sq]
    · intro β _ hn
      rw [mul_smul_comm,smul_mul_assoc,mul_assoc,mul_assoc,← map_mul,P_orth hn,
        map_zero,mul_zero,mul_zero,smul_zero]
    simp
  · intro γ _ hn
    simp only [mul_sum,mul_smul_comm,← mul_assoc,P_orth (Ne.symm hn),zero_mul,smul_zero,
      sum_const_zero]
  simp

theorem jm_refl (n : ℕ) (t : ℝ) : jm (le_refl n) t = 1 := by
  calc
    _ = ∑ ν : n.Partition, P ν := by
      refine sum_congr rfl fun ν _ => ?_
      rw [sum_eq_single ν]
      · simp [charPoly,skew]
      · intro β _ hn; rw [incl_refl,P_orth (Ne.symm hn),smul_zero]
      simp
    _ = _ := sum_P _

theorem P_detect (h : m ≤ n) {x y : A n}
    (e : ∀ μ : m.Partition, ∀ ν : n.Partition, P ν*x*incl h (P μ)=P ν*y*incl h (P μ)) :
    x = y := by
  have h1 := sum_congr (s₁ := univ) rfl fun μ _ => sum_congr (s₁ := univ) rfl fun ν _ => e μ ν
  simpa only [← sum_mul,sum_P,one_mul,← mul_sum,← map_sum,map_one,mul_one] using h1

theorem jm_cut (k : l ≤ m) (h : m ≤ n) (t : ℝ) :
    jm h t * incl h (jm k t) = jm (k.trans h) t := by
  apply P_detect (k.trans h)
  intro α ν
  rw [jm_scalar (k.trans h),← incl_comp h k,mul_assoc (P ν),mul_assoc,← map_mul]
  let y := jm k t * incl k (P α)
  have he (μ : m.Partition) :
      P ν * jm h t * incl h (P μ * y) =
      charPoly α ν t • (P ν * incl h (P μ * incl k (P α))) := by
    unfold y
    rw [← mul_assoc (P μ),jm_scalar k,map_smul,mul_smul_comm,map_mul,
      ← mul_assoc,jm_scalar h,smul_mul_assoc,smul_smul,mul_comm (charPoly α μ t),
      mul_assoc,← map_mul]
    by_cases hp : paths α μ = 0
    · rw [no_path k μ α hp,map_zero,mul_zero,smul_zero,smul_zero]
    by_cases hq : paths μ ν = 0
    · rw [map_mul,← mul_assoc,no_path h ν μ hq,zero_mul,smul_zero,smul_zero]
    rw [charPoly_comp (path_inclusion k hp) (path_inclusion h hq)]
  have hh := sum_congr (s₁ := univ) rfl fun μ _ => he μ
  simp only [← mul_sum,← map_sum,← sum_mul,sum_P,one_mul,← smul_sum] at hh
  simpa only [y,mul_assoc,incl_comp] using hh


theorem skew_edge {μ : m.Partition} {ν : (m+1).Partition} (he : μ ∈ parents ν) :
    ∃ b, skew μ ν = {b} ∧ c μ ν = (cellContent b:ℝ) := by
  obtain ⟨b,hb,h₁,h₂⟩ := has_content he
  refine ⟨b,?_,h₂⟩
  rw [skew,← h₁,hb.cells_erase]
  ext x
  simp only [mem_sdiff,mem_singleton]
  by_cases hx : x = b
  · simp [hx,hb.mem]
  simp [hx]

theorem jm_single (m : ℕ) (t : ℝ) :
    jm (Nat.le_succ m) t = t • (1:A (m+1)) - J m := by
  apply P_detect (Nat.le_succ m)
  intro μ ν
  rw [jm_scalar,mul_sub,sub_mul,mul_smul_comm,mul_one,smul_mul_assoc,
    mul_assoc, (J_comm _).eq,← mul_assoc]
  change _ • E μ ν = _ • E μ ν - E μ ν * J m
  rw [E_J,← sub_smul]
  by_cases he : μ ∈ parents ν
  · obtain ⟨b,hb,he⟩ := skew_edge he
    rw [charPoly,hb,prod_singleton,he]
  rw [E_none he,smul_zero,smul_zero]

theorem jm_absorb (h : m ≤ n) (μ : m.Partition) (ν : n.Partition) (t : ℝ) :
    jm h t * strip h μ ν = charPoly μ ν t • strip h μ ν := by
  rw [strip,filterBlock,← mul_assoc,← (P_comm _ _).eq,← mul_assoc,← mul_assoc,
    jm_scalar,smul_mul_assoc,mul_assoc]

theorem jm_last (h : m ≤ n) (t : ℝ) :
    jm (h.trans (Nat.le_succ n)) t = (t • (1:A (n+1)) - J n)*nextAlg (jm h t) := by
  rw [← jm_cut h (Nat.le_succ n),jm_single]

theorem jm_first (h : m+1 ≤ n) (t : ℝ) :
    jm ((Nat.le_succ m).trans h) t = jm h t*incl h (t • (1:A (m+1)) - J m) := by
  rw [← jm_cut (Nat.le_succ m) h,jm_single]

end OrdinaryLieb.Exchange
