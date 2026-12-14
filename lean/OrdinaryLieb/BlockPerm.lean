module
public import OrdinaryLieb.Symmetrizer
public import OrdinaryLieb.LRCharacters
public import TauCeti.RepresentationTheory.Symmetric.Specht.Pieri

/-! The two block inclusions and the suffix symmetrizer. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
open scoped Classical
variable {m k n : ℕ} {h : m ≤ n}

theorem Inside.fixes {g : SG n} (hs : Inside (unseen h) g) : Fixes m g :=
  fun i hi => hs i (by rw [mem_unseen];omega)
theorem Fixes.inside {g : SG n} (h : m ≤ n) (hs : Fixes m g) : Inside (unseen h) g :=
  fun i hi => hs i (by rw [mem_unseen] at hi;omega)

theorem sym_fixed (h : m ≤ n) : Fixed h (symmOn (unseen h)) :=
  fun z => (sym_comm (fun _ hg => hg.fixes.comm h z)).symm

abbrev cut (m k : ℕ) : m ≤ m+k := Nat.le_add_right m k
def after (m : ℕ) (k : ℕ) : SG k →* SG (m+k) :=
  (Perm.finSumPermHom m k).comp (MonoidHom.inr _ _)

theorem after_def (m : ℕ) (g : SG k) : after m k g = Perm.finSumPermHom m k (1,g) := rfl

theorem after_in (m : ℕ) (g : SG k) (i : Fin k) :
    after m k g (i.natAdd m) = (g i).natAdd m :=
  by rw [after_def,Perm.finSumPermHom_apply,Perm.finSumPerm_apply_natAdd]

theorem after_out (m : ℕ) (g : SG k) (i : Fin m) :
    after m k g (i.castAdd k) = i.castAdd k :=
  by rw [after_def,Perm.finSumPermHom_apply,Perm.finSumPerm_apply_castAdd];rfl

theorem after_fixes (m : ℕ) (g : SG k) : Fixes m (after m k g) := by
  intro i hi
  exact after_out m g ⟨i.val,hi⟩

theorem after_inj (m k : ℕ) : Function.Injective (after m k) :=
  fun _ _ h => (Prod.mk.inj (Perm.finSumPermHom_injective m k h)).2

theorem after_surj {g : SG (m+k)} (h : Fixes m g) : ∃ f, after m k f = g := by
  have hg : g ∈ (Perm.finSumPermHom m k).range := by
    rw [Perm.mem_range_finSumPermHom_iff]
    intro i
    exact ⟨fun hh => lt_of_not_ge fun ht => not_le.mpr hh (h.out ht),
      fun hi => by rw [h _ hi];exact hi⟩
  obtain ⟨⟨a,b⟩,ha⟩ := hg
  have he : a = 1 := by
    ext i
    have hh := h (i.castAdd k) (by simp)
    rw [← ha,Perm.finSumPermHom_apply,Perm.finSumPerm_apply_castAdd] at hh
    exact congrArg (Fin.val (n:=m+k)) hh
  exact ⟨b,by subst a;exact ha⟩

theorem first_def (a : SG m) (k : ℕ) :
    extend (cut m k) a = Perm.finSumPermHom m k (a,1) := by
  apply Equiv.ext
  intro i
  induction i using Fin.addCases with
  | left i =>
    rw [Perm.finSumPermHom_apply,Perm.finSumPerm_apply_castAdd]
    exact extend_in _ _ _
  | right i =>
    rw [Perm.finSumPermHom_apply,Perm.finSumPerm_apply_natAdd,
      extend_out _ _ (by simp),Perm.one_apply]

theorem block_product (a : SG m) (b : SG k) :
    extend (cut m k) a * after m k b = Perm.finSumPermHom m k (a,b) := by
  rw [first_def,after_def,← map_mul]
  simp

theorem after_sum {E : Type*} [AddCommMonoid E] (m k : ℕ) (f : SG (m+k) → E) :
    ∑ g : SG k, f (after m k g) = ∑ g ∈ groupOn (unseen (cut m k)), f g := by
  refine sum_bij (fun g _ => after m k g) ?_ (fun _ _ _ _ h => after_inj m k h) ?_
    (fun _ _ => rfl)
  · exact fun g _ => mem_groupOn.mpr ((after_fixes m g).inside _)
  · intro g hg
    obtain ⟨x,hx⟩ := after_surj (mem_groupOn.mp hg).fixes
    exact ⟨x,mem_univ _,hx⟩

theorem after_sym (m k : ℕ) :
    symmOn (unseen (cut m k)) = ((k.factorial:ℝ)⁻¹) • ∑ g : SG k, U (after m k g) := by
  have h := after_sum m k (fun _ => (1:ℕ))
  simp only [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,smul_eq_mul,
    mul_one] at h
  rw [symmOn,← after_sum,← h]

end OrdinaryLieb.Exchange
