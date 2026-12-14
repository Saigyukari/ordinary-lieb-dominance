module
public import OrdinaryLieb.WalkPool

/-! The coherent weights on the unused subset can be summed exactly.
In particular the case with no unused labels needs no limit. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Walk
open Finset Matrix Function
open scoped Classical
variable {C ι : Type} [Fintype ι] [DecidableEq ι] [Fintype C]
  {r g : C → ι} {s : Finset ι} {N m : ℕ} {a b : ℝ}

def weight (a b : ℝ) (N : ℕ) (s : Finset ι) := a^s.card*b^(N-s.card)
def scale (a b : ℝ) (N m l : ℕ) := a^(N-m+l+l)*(2*a*b)^(m-l)
def wave (r : C → ι) (P : (C → ι) → ℂ) (a b : ℝ) : State C ι :=
  fun g s => if Pair r g ∧ s ⊆ pool r g then P g * weight a b (spare C ι) s else 0
variable [DecidableEq C]
def mass (r : C → ι) (P : (C → ι) → ℂ) :=
  ∑ g : C → ι, if Pair r g then ‖P g‖^2 else 0

omit [DecidableEq ι] in
theorem mass_nonneg (r : C → ι) (P : (C → ι) → ℂ) : 0 ≤ mass r P := by
  unfold mass
  exact sum_nonneg fun _ _ => by split <;> positivity

omit [DecidableEq ι] [Fintype ι] [Fintype C] [DecidableEq C] in
theorem base_weight (hs : s.card ≤ N) (a b : ℝ) :
    ∑ t ∈ s.powerset, weight a b s.card t * weight b a N t = scale a b N s.card 0 := by
  have he (t) (ht : t ∈ s.powerset) : weight a b s.card t * weight b a N t =
      a^(N-s.card)*(a*b)^t.card*(a*b)^(s.card-t.card) := by
    have hi := card_le_card (mem_powerset.mp ht)
    rw [weight,weight,show N-t.card = N-s.card+(s.card-t.card) by omega,pow_add,
      mul_pow,mul_pow]
    ring
  rw [sum_congr rfl he,scale]
  simp only [mul_assoc,← mul_sum,Nat.add_zero,Nat.sub_zero]
  rw [sum_pow_mul_eq_add_pow,← two_mul]

omit [Fintype ι] [Fintype C] [DecidableEq C] in
theorem insert_weight {q : ι} {t : Finset ι} (hq : q ∈ s) (ht : t ∈ (s.erase q).powerset)
    (a b : ℝ) : weight a b s.card (insert q t) = a * weight a b (s.erase q).card t := by
  have hn : q ∉ t := fun he => notMem_erase _ _ ((mem_powerset.mp ht) he)
  rw [weight,weight,card_insert_of_notMem hn,card_erase_of_mem hq,pow_succ',
    show s.card-(t.card+1) = s.card-1-t.card by omega,mul_assoc]

theorem sum_wave (r : C → ι) (P : (C → ι) → ℂ) (f : State C ι) (a b : ℝ) :
    ∑ s, ∑ g, wave r P a b g s * f g s =
      ∑ g : C → ι, if Pair r g then P g *
        ∑ s ∈ (pool r g).powerset, (weight a b (spare C ι) s:ℂ)*f g s else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  by_cases h : Pair r g
  · rw [ite_eq_left h,mul_sum]
    symm
    refine sum_subset_zero_on_sdiff (subset_univ _) ?_ ?_
    · intro s hs
      have hn := (mem_sdiff.mp hs).2
      simp [wave,h,show ¬s ⊆ pool r g by simpa using hn]
    · exact fun s hs => by simp [wave,h,mem_powerset.mp hs,mul_assoc]
  · simp [wave,h]

theorem energy_wave (r : C → ι) (P : (C → ι) → ℂ) (h : a^2+b^2 = 1) :
    energy (wave r P a b) = mass r P := by
  rw [energy,mass,sum_comm]
  refine sum_congr rfl fun g _ => ?_
  by_cases hp : Pair r g
  · rw [ite_eq_left hp]
    have he : (∑ s, ‖wave r P a b g s‖^2) = ‖P g‖^2 *
        ∑ t ∈ (pool r g).powerset, (a^2)^t.card*(b^2)^((pool r g).card-t.card) := by
      rw [mul_sum]
      symm
      refine sum_subset_zero_on_sdiff (subset_univ _) ?_ ?_
      · intro s hs
        have hn := (mem_sdiff.mp hs).2
        simp [wave,hp,show ¬s ⊆ pool r g by simpa using hn]
      · intro s hs
        simp only [wave,ite_eq_left (And.intro hp (mem_powerset.mp hs)),weight,hp.pool_size,
          norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
        rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul,mul_comm 2,mul_comm 2]
    rw [he,sum_pow_mul_eq_add_pow,h,one_pow,mul_one]
  · simp [wave,hp]

end OrdinaryLieb.Walk
