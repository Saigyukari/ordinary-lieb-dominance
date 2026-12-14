module
public import OrdinaryLieb.WalkWeights

/-! Every admissible path visits one new site at each move. Summing
the initial pool over all subsets gives a constant independent of the path. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Walk
open Finset Matrix Function
open scoped Classical
variable {C ι : Type} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C]
  {r g : C → ι} {s : Finset ι} {N m l : ℕ}

omit [Fintype ι] [Fintype C] [DecidableEq C] [DecidableEq ι] in
theorem scale_step (hm : m ≤ N) (hl : l+1 ≤ m) (a b : ℝ) :
    a * scale a b N (m-1) l = scale a b N m (l+1) := by
  rw [scale,scale,show N-m+(l+1)+(l+1) = N-(m-1)+l+l+1 by omega,
    show m-(l+1) = m-1-l by omega,pow_succ']
  ring

theorem weight_travel (B : Matrix ι ι ℂ) (P : (C → ι) → ℂ) (a b : ℝ)
    (L : List C) (h : Pair r g) (hs : s ⊆ pool r g) (hl : L.length ≤ s.card) :
    (∑ t ∈ s.powerset, (weight a b s.card t:ℂ) * travel B L (wave r P b a) g t) =
      (scale a b (spare C ι) s.card L.length:ℂ)*travel B L (fun g _ => P g) g s := by
  induction L generalizing s g with
  | nil =>
    have hp : s.card ≤ spare C ι := (card_le_card hs).trans_eq h.pool_size
    rw [List.length_nil,← base_weight hp,Complex.ofReal_sum,sum_mul]
    refine sum_congr rfl fun t ht => ?_
    have hu := (mem_powerset.mp ht).trans hs
    simp only [travel,List.foldr_nil,wave,ite_eq_left (And.intro h hu),Complex.ofReal_mul]
    ring
  | cons c L ih =>
    have hp : s.card ≤ spare C ι := (card_le_card hs).trans_eq h.pool_size
    simp only [List.length_cons] at hl ⊢
    simp only [show ∀ f : State C ι, travel B (c::L) f = step B c (travel B L f)
      from fun _ => rfl,step,mul_sum]
    rw [sum_marked]
    refine sum_congr rfl fun q hq => ?_
    have he := ih (h.advance c (hs hq)) (pool_erase hs c q)
      (by rw [card_erase_of_mem hq]; omega)
    rw [← scale_step hp hl,← card_erase_of_mem hq,Complex.ofReal_mul]
    rw [show ∀ x y z t : ℂ, x*y*(z*t) = x*z*(y*t) from fun _ _ _ _ => by ring,
      ← he,mul_sum]
    refine sum_congr rfl fun t ht => ?_
    have hn : q ∉ t := fun hh => notMem_erase _ _ ((mem_powerset.mp ht) hh)
    rw [insert_weight hq ht,erase_insert hn,Complex.ofReal_mul]
    ring

def rooted (B : Matrix ι ι ℂ) (r : C → ι) (L : List C)
    (P Q : (C → ι) → ℂ) : ℂ :=
  ∑ g : C → ι, if Pair r g then
    P g * travel B L (fun g _ => Q g) g (pool r g) else 0

theorem overlap (B : Matrix ι ι ℂ) (r : C → ι) (P Q : (C → ι) → ℂ)
    (a b : ℝ) (L : List C) (hl : L.length ≤ spare C ι) :
    (∑ s, ∑ g, wave r P a b g s * travel B L (wave r Q b a) g s) =
    ((scale a b (spare C ι) (spare C ι) L.length):ℂ)*rooted B r L P Q := by
  rw [sum_wave r P (travel B L (wave r Q b a)),rooted,mul_sum]
  apply sum_congr rfl
  intro g _
  by_cases h : Pair r g
  · have he := weight_travel B Q a b L h (Subset.refl (pool r g)) (h.pool_size ▸ hl)
    rw [h.pool_size] at he
    rw [ite_eq_left h,ite_eq_left h,he]
    ring
  · simp [h]

end OrdinaryLieb.Walk
