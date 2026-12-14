module
public import OrdinaryLieb.WalkCount

/-! Matching the sum of all path expressions to an actual mode.
Using a relabeling average avoids choosing a canonical root or ordering
cycles of equal lengths. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Walk
open Finset Matrix Equiv Function
open scoped Classical
variable {C ι : Type} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C]
  {r g : C → ι} {μ : Multiset ℕ} {A B : Matrix ι ι ℂ}

def system (A B : Matrix ι ι ℂ) (L : List C) :=
  ∑ r : C → ι, rooted B r L (front A r) (back A r)

theorem Pair.average (h : Pair r g) (L : List C) (hl : L.length ≤ spare C ι)
    (ha : ∀ i, A i i = 1) (hb : ∀ i j, i ≠ j → B i j = A i j) :
    (∑ π : Perm ι, front (changeLabels A π) r g *
      travel (changeLabels B π) L (fun g _ => back (changeLabels A π) r g) g (pool r g)) =
      ((spare C ι).descFactorial L.length:ℂ)*meanWord A (kind L) := by
  have he := h.start.average L (by rw [h.pool_size]; exact hl) ha hb
  simpa only [paths,front,chain,mul_one,layout,List.length_singleton,kind,h.pool_size] using he

theorem total (L : List C) (hl : L.length ≤ spare C ι)
    (ha : ∀ i, A i i = 1) (hb : ∀ i j, i ≠ j → B i j = A i j) :
    (∑ π : Perm ι, system (changeLabels A π) (changeLabels B π) L) =
      ((Fintype.card ι).descFactorial (2*Fintype.card C+L.length):ℂ) * meanWord A (kind L) := by
  have he := Nat.descFactorial_mul_descFactorial (n := Fintype.card ι)
    (show 2*Fintype.card C ≤ 2*Fintype.card C+L.length by omega)
  rw [Nat.add_sub_cancel_left] at he
  rw [← he,mul_comm ((Fintype.card ι-2*Fintype.card C).descFactorial _),
    Nat.cast_mul,mul_assoc,← sum_pairs]
  unfold system rooted
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  by_cases h : Pair r g
  · simp only [ite_eq_left h]
    exact h.average L hl ha hb
  simp [h]

theorem orbit_identity (L : List C)
    (hl : L.length ≤ spare C ι) (hs : μ.sum = 2*Fintype.card C+L.length)
    (hk : kind L = μ) (ha : ∀ i, A i i = 1) (hb : ∀ i j, i ≠ j → B i j = A i j)
    (hm : μ ∈ modes ι) :
    (∑ π : Perm ι, system (changeLabels A π) (changeLabels B π) L) =
      (Fintype.card (Perm ι):ℂ)*(zFactor μ * modeWord A μ) := by
  have hp : 0 < (fiber ι μ).card := Nat.cast_pos.mp
    ((fiber_card hm).symm ▸ mass_pos hm : (0:ℝ) < (fiber ι μ).card)
  rw [total L hl ha hb,hk,← hs,← fiber_card_mul hm,Nat.cast_mul,meanWord]
  field_simp

end OrdinaryLieb.Walk
