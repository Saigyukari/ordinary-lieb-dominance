module
public import OrdinaryLieb.WalkCycles
public import OrdinaryLieb.AllReps

/-! Average over relabelings. The contribution from any closed path
system then depends only on the lengths. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Walk
open Finset Matrix Equiv Function
open scoped Classical
variable {C ι : Type} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C]
  {r g : C → ι} {t : C → List ι} {s : Finset ι} {μ : Multiset ℕ}

def changeLabels (A : Matrix ι ι ℂ) (π : Perm ι) := A.submatrix π π
def meanWord (A : Matrix ι ι ℂ) (μ : Multiset ℕ) :=
  (Fintype.card (Perm ι) : ℂ) * modeWord A μ / (fiber ι μ).card

theorem sameWord (A : Matrix ι ι ℂ) {σ τ : Perm ι} (h : σ.cycleType = τ.cycleType) :
    (∑ π : Perm ι, word (changeLabels A π) σ) = ∑ π : Perm ι, word (changeLabels A π) τ := by
  obtain ⟨u,rfl⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr h)
  symm
  refine Fintype.sum_equiv (Equiv.mulRight u) _ _ fun π => ?_
  simp only [changeLabels,word_congr,permCongr_eq_mul]
  simp [mul_assoc]

theorem sumWord (A : Matrix ι ι ℂ) {σ : Perm ι} (h : σ.cycleType = μ) :
    (∑ π : Perm ι, word (changeLabels A π) σ) = meanWord A μ := by
  have hp : 0 < (fiber ι μ).card := card_pos.mpr ⟨σ,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  rw [meanWord,eq_div_iff (by positivity),mul_comm,← nsmul_eq_mul,← sum_const]
  have he (τ : Perm ι) (ht : τ ∈ fiber ι μ) := sameWord A (h.trans (mem_filter.mp ht).2.symm)
  rw [sum_congr rfl he,sum_comm,← card_univ,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun π _ => ?_
  refine sum_equiv π.permCongr ?_ (fun τ _ => word_congr π A τ)
  simp [fiber,permCongr_eq_mul,Perm.cycleType_conj]

def layout (t : C → List ι) (L : List C) : Multiset ℕ :=
  ∑ c, ({(t c).length+1+L.count c} : Multiset ℕ)

omit [DecidableEq ι] [Fintype ι] in
theorem layout_more (t : C → List ι) (L : List C) (c : C) (q : ι) :
    layout (more t c q) L = layout t (c::L) := by
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i = c
  · simp [more,hi]; omega
  simp [more,hi,Ne.symm hi]

theorem Forest.average (h : Forest r g t s) (L : List C) (hl : L.length ≤ s.card)
    {A B : Matrix ι ι ℂ} (ha : ∀ i, A i i = 1) (hb : ∀ i j, i ≠ j → B i j = A i j) :
    (∑ π : Perm ι, paths (changeLabels A π) r t *
      travel (changeLabels B π) L (fun g _ => back (changeLabels A π) r g) g s) =
      (s.card.descFactorial L.length:ℂ)*meanWord A (layout t L) := by
  induction L generalizing g t s with
  | nil =>
    obtain ⟨σ,he,hw⟩ := h.finish
    simp only [travel,List.foldr_nil,List.length_nil,Nat.descFactorial_zero,Nat.cast_one,one_mul]
    have hx : σ.cycleType = layout t [] := by simp [layout,he]
    rw [← sumWord A hx]
    exact sum_congr rfl fun π _ => (hw (changeLabels A π) (fun i => ha (π i))).symm
  | cons c L ih =>
    rw [List.length_cons] at hl ⊢
    simp only [show ∀ π : Perm ι, travel (changeLabels B π) (c::L)
      (fun g _ => back (changeLabels A π) r g) =
        step (changeLabels B π) c (travel (changeLabels B π) L
        (fun g _ => back (changeLabels A π) r g)) from fun _ => rfl,step,mul_sum]
    rw [sum_comm]
    have hs : s.card.descFactorial (L.length+1) = s.card*(s.card-1).descFactorial L.length := by
      simpa [Nat.sub_add_cancel (show 1 ≤ s.card by omega)] using
        Nat.succ_descFactorial_succ (s.card-1) L.length
    rw [hs,Nat.cast_mul,mul_assoc,← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun q hq => ?_
    have hu := ih (h.advance c hq) (by rw [card_erase_of_mem hq]; omega)
    rw [layout_more,card_erase_of_mem hq] at hu
    rw [← hu]
    refine sum_congr rfl fun π _ => ?_
    have he : changeLabels B π (g c) q = changeLabels A π (g c) q :=
      hb _ _ (π.injective.ne (h.no_loop c hq))
    rw [h.paths_more,he,mul_assoc]

end OrdinaryLieb.Walk
