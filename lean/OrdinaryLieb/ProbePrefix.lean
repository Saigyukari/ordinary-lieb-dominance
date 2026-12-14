module
public import OrdinaryLieb.ProbeResolution

/-! Restricting the old tensor to a subset of positions. The unobserved
positions are traced out. The retained shapes are subdiagrams. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} [Fintype D] [DecidableEq D] {m k n : ℕ}

open YoungDiagram
variable {b q : ℕ}
abbrev front (m k : ℕ) := (univ : Finset (Fin m)).map (Fin.castAddEmb k)
def atEnd (y : Ket (m+k) D) (w : Words k D) : Ket m D := fun i => y (Fin.append i w)

theorem prefix_mask (u v : D → ℂ) (s : Finset (Fin m)) (y : Ket (m+k) D)
    (i : Words m D) (w : Words k D) :
    (mask u v (s.map (Fin.castAddEmb k)) *ᵥ y) (Fin.append i w) =
    (mask u v s *ᵥ atEnd y w) i := by
  induction s using Finset.induction_on generalizing i with
  | empty => simp only [map_empty,mask_empty,one_mulVec];rfl
  | @insert p s hp ih =>
    have hn : Fin.castAddEmb k p ∉ s.map (Fin.castAddEmb k) :=
      fun h => hp ((mem_map' _).mp h)
    rw [map_insert,mask_insert _ _ hn,mask_insert _ _ hp,← mulVec_mulVec,← mulVec_mulVec,
      op_at,op_at]
    simp only [Fin.coe_castAddEmb,Fin.append_left,update_left,ih]

theorem hit_prefix (s : Finset (Fin m)) (y : Ket (m+k) D) (V : Fin b → D → ℂ) :
    hit y V (s.map (Fin.castAddEmb k)) = ∑ w : Words k D, hit (atEnd y w) V s := by
  simp only [hit,card_map,← Complex.re_sum,← probe_sum]
  congr 1
  apply probe_congr
  intro u v
  rw [← mul_sum,ip_eq y,sum_split_words (m:=m) (k:=k),sum_comm]
  simp only [prefix_mask,ip_eq,atEnd]

theorem B_front (y : Ket (m+k) D) (V : Fin b → D → ℂ) (j : ℕ) :
    BOn y V (front m k) j = ∑ w : Words k D, B (atEnd y w) V j := by
  unfold B BOn front
  rw [powersetCard_map,sum_map,sum_comm (f:=fun w s => hit (atEnd y w) V s)]
  exact sum_congr rfl fun s _ => hit_prefix s y V

theorem atEnd_off {y : Ket (m+k) D} {ν : (m+k).Partition} (hy : run (P ν) y=y)
    (w : Words k D) (μ : m.Partition) (he : ¬ ofPartition μ ≤ ofPartition ν) :
    run (P μ) (atEnd y w) = 0 := by
  funext i
  unfold atEnd
  rw [← run_incl,← hy,← run_mul,← (P_comm _ _).eq,off_shape _ _ _ he,run_zero]
  rfl

theorem prefix_coloring {c : Coloring (m+k) b} {S : Finset (Fin b)} (hs : S.card=q)
    (h : selected c S = front m k) :
    ∃ a : Coloring m q, ∀ g ∈ stays a, extend (cut m k) g ∈ stays c := by
  have ht i : c (Fin.castAdd k i) ∈ S :=
    (mem_selected _ _ _).mp (by rw [h];exact mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  let e := equivFinOfCardEq hs
  let a (i : Fin m) := e ⟨_,ht i⟩
  refine ⟨a,fun g hg => stays_iff.mpr ?_⟩
  funext i
  rw [Function.comp_apply]
  induction i using Fin.addCases with
  | left i =>
    have he : extend (cut m k) g (i.castAdd k) = (g i).castAdd k := extend_in _ _ _
    rw [he]
    exact congrArg Subtype.val (e.injective (show a (g i) = a i from congrFun (stays_iff.mp hg) i))
  | right i => rw [extend_out _ _ (by simp)]

theorem Alternates.atEnd {c : Coloring (m+k) b} {y : Ket (m+k) D} (ha : Alternates c y)
    {a : Coloring m q} (he : ∀ g ∈ stays a, extend (cut m k) g ∈ stays c) (w : Words k D) :
    Alternates a (Slots.atEnd y w) := by
  intro g hg
  have h := ha _ (he g hg)
  rw [← incl_U,sgn_extend] at h
  funext i
  unfold Slots.atEnd
  rw [← run_incl,h,Pi.smul_apply]
  rfl

end OrdinaryLieb.Slots
