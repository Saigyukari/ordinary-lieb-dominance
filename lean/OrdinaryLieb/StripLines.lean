module
public import OrdinaryLieb.PieriTrace

/-! The line for a horizontal strip and the composition of two such lines. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
open scoped Classical
variable {l m n : ℕ} {h : m ≤ n} {k : l ≤ m} {μ : m.Partition} {ν : n.Partition}
  {α : l.Partition} {x y : A n}

theorem Fixed.mul (hx : Fixed h x) (hy : Fixed h y) : Fixed h (x*y) :=
  fun z => (hx z).mul_left (hy z)

theorem Fixed.shrink (hx : Fixed h x) (k : l ≤ m) : Fixed (k.trans h) x := by
  intro z
  rw [← incl_comp h k]
  exact hx _

theorem Fixed.lift {p : A m} (hk : Fixed k p) (h : m ≤ n) :
    Fixed (k.trans h) (incl h p) := by
  intro z
  rw [← incl_comp h k]
  exact (hk z).map _

theorem filter_proj (h : m ≤ n) (μ : m.Partition) : Proj (filterBlock h μ) :=
  ((P_proj μ).map (extend h)).mul (sym_proj _) (sym_fixed h _).symm

theorem strip_proj (h : m ≤ n) (μ : m.Partition) (ν : n.Partition) : Proj (strip h μ ν) :=
  (P_proj ν).mul (filter_proj _ _) (P_comm ν _)

theorem filter_fixed (h : m ≤ n) (μ : m.Partition) : Fixed h (filterBlock h μ) :=
  Fixed.mul (fun z => (P_comm μ z).map _) (sym_fixed h)

theorem strip_fixed (h : m ≤ n) (μ : m.Partition) (ν : n.Partition) : Fixed h (strip h μ ν) :=
  Fixed.mul (fun _ => P_comm ν _) (filter_fixed h μ)

theorem filter_absorb (h : m ≤ n) (μ : m.Partition) :
    filterBlock h μ*incl h (P μ) = filterBlock h μ := by
  rw [filterBlock,mul_assoc,(sym_fixed h _).eq,← mul_assoc,← map_mul,P_sq]

theorem strip_zero (h : m ≤ n) (he : ¬ Horizontal μ ν) : strip h μ ν = 0 := by
  apply (strip_proj _ _ _).zero
  rw [strip,reg_P_mul,pieri,ite_eq_right he,mul_zero]

theorem strip_line (h : m ≤ n) (he : Horizontal μ ν) : Line h μ ν (strip h μ ν) where
  proj := strip_proj _ _ _
  fixed := strip_fixed _ _ _
  initial := by rw [strip,mul_assoc,filter_absorb]
  terminal := by rw [strip,← mul_assoc,P_sq]
  size := by rw [strip,reg_P_mul,pieri,ite_eq_left he]

@[simp] theorem strip_sym (h : m ≤ n) (μ : m.Partition) (ν : n.Partition) :
    strip h μ ν * symmOn (unseen h) = strip h μ ν := by
  rw [strip,filterBlock,mul_assoc,mul_assoc,(sym_proj _).square]

theorem strip_sym' (h : m ≤ n) (μ : m.Partition) (ν : n.Partition) :
    symmOn (unseen h) * strip h μ ν = strip h μ ν := by
  simpa only [dag_mul,(strip_proj _ _ _).self,sym_dag] using congrArg dag (strip_sym h μ ν)

theorem strip_sum (h : m ≤ n) (μ : m.Partition) :
    ∑ ν : n.Partition, strip h μ ν = filterBlock h μ := by
  simp only [strip,← sum_mul,sum_P,one_mul]

namespace Line
variable {p : A m} {q : A n}

theorem contract (hq : Line h μ ν q) (x : A m) :
    reg (q * incl h x) = reg q * tr μ x := by
  simpa only [hq.initial] using compress_inside h μ x q hq.fixed

theorem ratio (hp : Line k α μ p) : tr μ p = fraction α μ := by
  apply mul_left_cancel₀ (pl_pos μ).ne'
  rw [← reg_P_mul,hp.terminal,hp.size]

theorem compose (hp : Line k α μ p) (hq : Line h μ ν q) :
    Line (k.trans h) α ν (q*incl h p) where
  proj := hq.proj.mul (hp.proj.map _) (hq.fixed _)
  fixed := (hq.fixed.shrink k).mul (hp.fixed.lift h)
  initial := by rw [← incl_comp h k,mul_assoc,← map_mul,hp.initial]
  terminal := by rw [← mul_assoc,hq.terminal]
  size := by
    rw [hq.contract,hp.ratio,hq.size,fraction,fraction,fraction]
    have := pos μ
    have := pos ν
    field_simp

end Line
end OrdinaryLieb.Exchange
