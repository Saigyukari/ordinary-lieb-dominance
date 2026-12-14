module
public import OrdinaryLieb.Repeat

/-! Move the weights of two incompatible outcomes to one of them.
The original expression is a weighted average of the two choices. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Draw
open Finset Function Equiv
open scoped Classical
variable {ι : Type} [DecidableEq ι] {k : ℕ}
  {w : ι → ℝ} {f : Fin k → ι} {x y : ι}

def push (w : ι → ℝ) (x y i : ι) :=
  if i = x then w x+w y else if i = y then 0 else w i

theorem push_nonneg (hw : ∀ i, 0 ≤ w i) (x y i : ι) : 0 ≤ push w x y i := by
  unfold push
  split
  · exact add_nonneg (hw _) (hw _)
  split
  · exact le_rfl
  exact hw _

theorem using_x (h : x ≠ y) (hf : Injective f) (hx : x ∈ Set.range f)
    (hy : y ∉ Set.range f) (w : ι → ℝ) :
    w x * wt (push w x y) f + w y * wt (push w y x) f =
      (w x+w y) * wt w f := by
  obtain ⟨c,rfl⟩ := hx
  have he : (∏ i ∈ univ.erase c, push w (f c) y (f i)) =
      ∏ i ∈ univ.erase c, w (f i) := by
    refine prod_congr rfl fun i hi => ?_
    have hu : f i ≠ y := fun e => hy ⟨i,e⟩
    simp [push,hu,hf.ne (mem_erase.mp hi).1]
  have hz : wt (push w y (f c)) f = 0 :=
    prod_eq_zero (mem_univ c) (by simp [push,h])
  rw [hz,mul_zero,add_zero,wt,wt,← mul_prod_erase _ _ (mem_univ c),he,
    ← mul_prod_erase univ (fun i => w (f i)) (mem_univ c)]
  simp only [push,ite_true]
  ring

theorem merge (h : x ≠ y) (hf : Injective f)
    (hi : ¬(x ∈ Set.range f ∧ y ∈ Set.range f)) (w : ι → ℝ) :
    w x * wt (push w x y) f + w y * wt (push w y x) f =
      (w x+w y) * wt w f := by
  by_cases hx : x ∈ Set.range f
  · exact using_x h hf hx (fun hy => hi ⟨hx,hy⟩) w
  by_cases hy : y ∈ Set.range f
  · rw [add_comm,add_comm (w x)]; exact using_x h.symm hf hy hx w
  have he (i : Fin k) : f i ≠ x ∧ f i ≠ y :=
    ⟨fun e => hx ⟨i,e⟩,fun e => hy ⟨i,e⟩⟩
  simp [wt,push,(fun i => (he i).1),(fun i => (he i).2),add_mul]

variable [Fintype ι]
def active (w : ι → ℝ) := univ.filter (fun i => w i ≠ 0)
omit [DecidableEq ι] in
@[simp] theorem active_mem : x ∈ active w ↔ w x ≠ 0 := by simp [active]

theorem push_sum (h : x ≠ y) (w : ι → ℝ) :
    ∑ i, push w x y i = ∑ i, w i := by
  have he (i : ι) : push w x y i = w i + (if i = x then w y else 0) -
      (if i = y then w y else 0) := by
    by_cases hx : i = x
    · subst i; simp [push,h]
    by_cases hy : i = y
    · subst i; simp [push,h.symm]
    simp [push,hx,hy]
  simp [he,sum_sub_distrib,sum_add_distrib]

theorem shrink (h : x ≠ y) (hx : x ∈ active w) (hy : y ∈ active w) :
    active (push w x y) ⊂ active w := by
  have he : active (push w x y) ⊆ active w := by
    intro i hi
    by_cases hh : i = x
    · exact hh.symm ▸ hx
    by_cases hu : i = y
    · exact hu.symm ▸ hy
    simpa [push,hh,hu] using hi
  exact (ssubset_iff_of_subset he).mpr ⟨y,hy,by simp [push,h.symm]⟩


def Sound (G : Finset (Fin k → ι)) (s : Finset ι) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ f ∈ G, x ∈ Set.range f ∧ y ∈ Set.range f

theorem compress (G : Finset (Fin k → ι)) (hg : ∀ f ∈ G, Injective f)
    {d : ℕ} (hk : k ≤ d) (U : Finset ι)
    (hc : ∀ s ⊆ U, Sound G s → s.card ≤ d)
    (hw : ∀ i, 0 ≤ w i) (hu : active w ⊆ U) :
    ∑ f ∈ G, wt w f ≤ ((d.descFactorial k:ℝ)/(d:ℝ)^k)*(∑ i, w i)^k := by
  generalize hs : active w = s
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    subst s
    by_cases he : Sound G (active w)
    · have hr := uniform hw (hc _ hu he) hk
      rw [show ∑ i ∈ active w, w i = ∑ i, w i from sum_filter_of_ne (p := fun i => w i ≠ 0) (fun _ _ h => h)] at hr
      refine le_trans ?_ hr
      rw [← sum_filter_of_ne (s := G) (p := fun f => ∀ i, f i ∈ active w)
        (f := wt w) (fun f _ hh i => active_mem.mpr (fun h =>
          hh (prod_eq_zero (mem_univ i) h)))]
      exact sum_le_sum_of_subset_of_nonneg (fun f hf => mem.mpr
        ⟨hg f (mem_filter.mp hf).1,(mem_filter.mp hf).2⟩) (fun _ _ _ => wt_nonneg hw _)
    unfold Sound at he
    push Not at he
    obtain ⟨x,hx,y,hy,h,he⟩ := he
    have h₁ := shrink h hx hy
    have h₂ := shrink h.symm hy hx
    have ha := ih _ h₁ (push_nonneg hw x y) (h₁.1.trans hu) rfl
    have hb := ih _ h₂ (push_nonneg hw y x) (h₂.1.trans hu) rfl
    rw [push_sum h] at ha
    rw [push_sum h.symm] at hb
    have hp : 0 < w x + w y := add_pos_of_pos_of_nonneg
      (lt_of_le_of_ne (hw _) (active_mem.mp hx).symm) (hw _)
    apply le_of_mul_le_mul_left _ hp
    rw [mul_sum]
    have hm (f) (hf : f ∈ G) := (merge h (hg _ hf) (fun hh => he _ hf hh.1 hh.2) w).symm
    rw [sum_congr rfl hm,sum_add_distrib,← mul_sum,← mul_sum,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left ha (hw _)) (mul_le_mul_of_nonneg_left hb (hw _))


end OrdinaryLieb.Draw
