module
public import OrdinaryLieb.ScalarReduction

/-! Decompose a tensor according to which old positions lie in the fresh span. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D E : Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E] {m k n b : ℕ}


open Sum
def active (w : Words n (D ⊕ E)) := univ.filter fun i => (w i).isLeft
def joinWords (i : Words m D) (w : Words k E) : Words (m+k) (D ⊕ E) :=
  Fin.append (inl ∘ i) (inr ∘ w)
def packed (y : Ket (m+k) (D ⊕ E)) (w : Words k E) : Ket m D :=
  fun i => y (joinWords i w)

omit [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E] in
theorem mem_active (w : Words n (D ⊕ E)) (i : Fin n) :
    i ∈ active w ↔ (w i).isLeft := by simp [active]

theorem left_front (i : Fin m) (k : ℕ) : Fin.castAdd k i ∈ front m k :=
  mem_map.mpr ⟨i,mem_univ _,rfl⟩
theorem right_front (m : ℕ) (i : Fin k) : Fin.natAdd m i ∉ front m k := by
  intro h
  obtain ⟨j,_,hj⟩ := mem_map.mp h
  simp only [Fin.coe_castAddEmb,Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd] at hj
  omega

omit [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E] in
theorem active_join (i : Words m D) (w : Words k E) :
    active (joinWords i w) = front m k := by
  ext j
  induction j using Fin.addCases with
  | left j => simp only [mem_active,joinWords,Fin.append_left,Function.comp_apply,isLeft_inl,left_front]
  | right j => simp only [mem_active,joinWords,Fin.append_right,Function.comp_apply,isLeft_inr,right_front,Bool.false_eq_true]

omit [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E] in
theorem join_active (w : Words (m+k) (D ⊕ E)) (h : active w = front m k) :
    ∃ i j, joinWords i j = w := by
  have hl (a : Fin m) : ∃ x, inl x = w (a.castAdd k) := by
    have ha := (mem_active w _).mp (h.symm ▸ left_front a k)
    cases he : w (a.castAdd k) with
    | inl x => exact ⟨_,rfl⟩
    | inr x => rw [he] at ha;contradiction
  have hr (a : Fin k) : ∃ x, inr x = w (a.natAdd m) := by
    have ha : a.natAdd m ∉ active w := by rw [h];exact right_front m a
    rw [mem_active] at ha
    cases he : w (a.natAdd m) with
    | inr x => exact ⟨_,rfl⟩
    | inl x => rw [he] at ha;contradiction
  choose i hi using hl
  choose j hj using hr
  refine ⟨i,j,?_⟩
  funext a
  induction a using Fin.addCases with
  | left a => simpa only [joinWords,Fin.append_left,Function.comp_apply] using hi a
  | right a => simpa only [joinWords,Fin.append_right,Function.comp_apply] using hj a

omit [DecidableEq D] [DecidableEq E] in
theorem sum_front (m k : ℕ) (F : Words (m+k) (D ⊕ E) → ℂ) :
    ∑ v with active v = front m k, F v =
      ∑ w : Words k E, ∑ i : Words m D, F (joinWords i w) := by
  symm
  rw [← Fintype.sum_prod_type']
  refine sum_bij (fun z _ => joinWords z.2 z.1) (fun _ _ =>
    mem_filter.mpr ⟨mem_univ _,active_join _ _⟩) ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨w,i⟩ _ ⟨u,j⟩ _ he
    apply Prod.ext
    · funext a
      simpa only [joinWords,Fin.append_right,Function.comp_apply,inr.injEq] using
        congrFun he (a.natAdd m)
    funext a
    simpa only [joinWords,Fin.append_left,Function.comp_apply,inl.injEq] using
      congrFun he (a.castAdd k)
  intro v hv
  obtain ⟨i,w,he⟩ := join_active v (mem_filter.mp hv).2
  exact ⟨(w,i),mem_univ _,he⟩

end OrdinaryLieb.Slots
