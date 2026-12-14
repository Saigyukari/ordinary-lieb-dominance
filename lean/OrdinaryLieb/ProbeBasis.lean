module
public import OrdinaryLieb.ProbeSpan

/-! An orthonormal family for a coordinate subspace, with the dimension
recorded explicitly for the contraction estimate. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} [Fintype D] {m k n : ℕ}

open Module
variable {I : Type} [Fintype I]
theorem orthogonal_coordinates (S : Submodule ℂ (I → ℂ)) :
    ∃ W : Fin (finrank ℂ S) → I → ℂ,
      (∀ i, W i ∈ S) ∧ (∀ i j, ip (W i) (W j) = if i=j then 1 else 0) ∧
      ∀ x ∈ S, ∑ i, ip (W i) x • W i = x := by
  let e : (I → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ I := (WithLp.linearEquiv 2 ℂ (I → ℂ)).symm
  let L := S.map e.toLinearMap
  have hd : finrank ℂ L = finrank ℂ S := e.finrank_map_eq _
  let b := stdOrthonormalBasis ℂ L
  let p : Fin (finrank ℂ S) ≃ Fin (finrank ℂ L) := finCongr hd.symm
  let Z := e.symm.toLinearMap.comp L.subtype
  have hz (x y : L) : ip (Z x) (Z y) = inner ℂ x y := by
    change ip _ _ = inner ℂ (x.val) (y.val)
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    rfl
  refine ⟨fun i => Z (b (p i)),?_,?_,?_⟩
  · intro i
    obtain ⟨y,hy,he⟩ := (b (p i)).property
    change e.symm (b (p i)).val ∈ S
    change e y = _ at he
    rw [← he,e.symm_apply_apply]
    exact hy
  · intro i j
    simp only [hz,orthonormal_iff_ite.mp b.orthonormal,p.injective.eq_iff]
  intro x hx
  let X : L := ⟨e x,Submodule.mem_map.mpr ⟨x,hx,rfl⟩⟩
  have he : Z X = x := e.symm_apply_apply _
  have hu := congrArg Z (b.sum_repr X)
  simp only [map_sum,map_smul,b.repr_apply_apply,← hz,he] at hu
  exact (Equiv.sum_comp p (fun i => ip (Z (b i)) x • Z (b i))).trans hu

variable {l d r : ℕ}
structure Schmidt (f : Ket (d+l) D) (v : Fin r → Ket d D) (u : Fin r → Ket l D) : Prop where
  left : ∀ i, Boson (v i)
  right : ∀ i, Boson (u i)
  ortho : ∀ i j, ip (v i) (v j) = if i=j then 1 else 0
  expand : f = ∑ i, tens (v i) (u i)

theorem Schmidt.unit {f : Ket (d+l) D} {v : Fin r → Ket d D} {u : Fin r → Ket l D}
    (s : Schmidt f v u) (i : Fin r) : energy (v i) = 1 := by
  apply Complex.ofReal_injective
  rw [← ip_self,s.ortho,ite_eq_left rfl,Complex.ofReal_one]

theorem schmidt_exists {f : Ket (d+l) D} (hf : Boson f) {N : ℕ}
    (hr : (curve f (k:=l)).rank ≤ N) :
    ∃ r ≤ N, ∃ v : Fin r → Ket d D, ∃ u, Schmidt f v u := by
  let X := (curve f (k:=l))ᵀ
  let S := Submodule.span ℂ (Set.range X.col)
  obtain ⟨v,hv,ho,hu⟩ := orthogonal_coordinates S
  refine ⟨finrank ℂ S,?_,v,fun i j => ip (v i) (X.col j),?_,?_,ho,?_⟩
  · unfold S X
    rw [Matrix.finrank_span_range_col,Matrix.rank_transpose]
    exact hr
  · intro i
    refine Submodule.span_induction (p:=fun x _ => Boson x) ?_ ?_ ?_ ?_ (hv i)
    · rintro _ ⟨j,rfl⟩;exact hf.first j
    · intro _ _;rfl
    · intro a b _ _ ha hb g w;rw [Pi.add_apply,ha,hb,Pi.add_apply]
    intro c a _ ha g w;rw [Pi.smul_apply,Pi.smul_apply,ha]
  · intro i g w
    have he : X.col (w ∘ g) = X.col w := funext fun t => hf.slice t g w
    exact congrArg (ip (v i)) he
  apply app_ext
  intro i j
  have he := congrFun (hu (X.col j) (Submodule.subset_span (Set.mem_range_self _))) i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
  simp only [Finset.sum_apply,tens_app,mul_comm (v _ _)]
  exact he.symm

end OrdinaryLieb.Slots
