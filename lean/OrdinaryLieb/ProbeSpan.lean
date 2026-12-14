module
public import OrdinaryLieb.MaskOrbit

/-! The last l indices of a symmetric product lie in the span of at
most binomial(b,l) symmetric products, one for each choice of input labels. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} {m k n : ℕ}

open Function
variable {l b d : ℕ}
theorem Boson.slice {f : Ket (n+k) D} (hf : Boson f) (w : Words n D) :
    Boson (Slots.slice f w) := by
  intro g z
  simpa only [Slots.slice,app_after] using hf (after n k g) (Fin.append w z)

theorem Boson.first {f : Ket (n+k) D} (hf : Boson f) (z : Words k D) :
    Boson (fun w => f (Fin.append (m:=n) w z)) := by
  intro g w
  simpa only [app_extend] using hf (extend (cut n k) g) (Fin.append w z)

theorem re_product (V : Fin n → D → ℂ) (g : SG n) (w : Words n D) :
    productKet V (w ∘ g) = productKet (V ∘ (⇑g⁻¹)) w := by
  unfold productKet
  conv_lhs => rw [← Equiv.prod_comp (g⁻¹:SG n)]
  simp

theorem built_perm (V : Fin n → D → ℂ) (g : SG n) :
    built (V ∘ g) = built V := by
  funext w
  rw [built,built,sym,sym]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _ fun x => ?_
  have h := re_product V (g⁻¹:SG n) (w ∘ x)
  rw [inv_inv] at h
  exact h.symm

theorem reorder {a b : Fin l → Fin n} (ha : Injective a) (hb : Injective b)
    (he : Set.range a = Set.range b) : ∃ g : SG l, a = b ∘ g := by
  let g := ((Equiv.ofInjective a ha).trans (Set.equivOfEq he)).trans (Equiv.ofInjective b hb).symm
  refine ⟨g,funext fun i => ?_⟩
  exact (congrArg Subtype.val ((Equiv.ofInjective b hb).apply_symm_apply
    ((Set.equivOfEq he) (Equiv.ofInjective a ha i)))).symm

abbrev picks (b l : ℕ) := powersetCard l (univ : Finset (Fin b))
def subprobe (V : Fin b → D → ℂ) (s : ↥(picks b l)) : Ket l D :=
  built (V ∘ s.val.orderEmbOfFin (mem_powersetCard.mp s.property).2)

theorem subprobe_mem (V : Fin b → D → ℂ) (a : Fin l → Fin b) (ha : Injective a) :
    built (V ∘ a) ∈ Submodule.span ℂ (Set.range (subprobe (l:=l) V)) := by
  let s := (univ : Finset (Fin l)).image a
  have hc : s.card = l := by rw [show s = _ from rfl,card_image_of_injective _ ha,card_univ,
    Fintype.card_fin]
  have hs : s ∈ picks b l := mem_powersetCard.mpr ⟨subset_univ _,hc⟩
  let x := s.orderEmbOfFin hc
  have he : Set.range a = Set.range x := by
    rw [show x = _ from rfl,range_orderEmbOfFin]
    simp [s]
  obtain ⟨g,hg⟩ := reorder ha x.injective he
  have hu : built (V ∘ a) = subprobe V (l:=l) ⟨s,hs⟩ := by
    rw [hg,← Function.comp_assoc,built_perm];rfl
  exact Submodule.subset_span ⟨_,hu.symm⟩

theorem built_slice (V : Fin (m+l) → D → ℂ) (i : Words m D) :
    slice (built V) i ∈ Submodule.span ℂ (Set.range (subprobe (l:=l) V)) := by
  let old (g : SG (m+l)) := productKet (V ∘ (⇑g⁻¹) ∘ Fin.castAdd l) i
  let new (g : SG (m+l)) := V ∘ (⇑g⁻¹) ∘ Fin.natAdd m
  have he : slice (built V) i = ((m+l).factorial:ℂ)⁻¹ •
      ∑ g : SG (m+l), old g • built (new g) := by
    have hb : Boson (slice (built V) i) := (Boson.sym _).slice i
    rw [← hb.fixed]
    funext j
    simp only [sym,slice,built,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun g _ => sum_congr rfl fun a _ => ?_
    rw [re_product V,productKet,Fin.prod_univ_add]
    simp only [Fin.append_left,Fin.append_right,Function.comp_apply,new,old,productKet]
    ring
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _
    (subprobe_mem _ _ (g⁻¹.injective.comp (Fin.natAdd_injective _ _))))


def resize (e : m=n) (f : Ket m D) : Ket n D := fun i => f (i ∘ Fin.cast e)

theorem resize_built (e : m=n) (V : Fin m → D → ℂ) :
    resize e (built V) = built (V ∘ Fin.cast e.symm) := by
  subst n
  rfl

abbrev assoc (m k n : ℕ) := Nat.add_assoc m k n

theorem slice_twice (f : Ket (m+(d+l)) D) (i : Words m D) (j : Words d D) :
    slice (slice f i) j =
      slice (resize (assoc m d l).symm f) (Fin.append i j) := by
  funext w
  change f (Fin.append i (Fin.append j w)) = f (Fin.append (Fin.append i j) w ∘ Fin.cast _)
  rw [Fin.append_assoc]
  congr 1

variable [Fintype D]
theorem slice_rank (V : Fin (m+(d+l)) → D → ℂ) (i : Words m D) :
    (curve (slice (built V) i) (k:=l)).rank ≤ (m+(d+l)).choose l := by
  let T := V ∘ Fin.cast (assoc m d l)
  have h : Submodule.span ℂ (Set.range (curve (slice (built V) i) (k:=l)).col) ≤
      Submodule.span ℂ (Set.range (subprobe (l:=l) T)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change slice (slice (built V) i) j ∈ _
    rw [slice_twice,resize_built]
    exact built_slice T _
  rw [← Matrix.finrank_span_range_col]
  apply le_trans (Submodule.finrank_mono h)
  apply le_trans (finrank_range_le_card _)
  rw [Fintype.card_coe,picks,card_powersetCard,card_univ,Fintype.card_fin,Nat.add_assoc]

end OrdinaryLieb.Slots
