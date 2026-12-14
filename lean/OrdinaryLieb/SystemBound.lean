module
public import OrdinaryLieb.PackedEdges

/-! A phase-sensitive mode estimate from any bounded completion
of the off-diagonal entries. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Walk
open Energy Finset Matrix Equiv
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
  {T : ℝ} {k : ℕ}

omit [DecidableEq ι] in
theorem Bounded.relabel (h : Bounded B T) (π : Perm ι) : Bounded (changeLabels B π) T := by
  intro x
  have he := h (x ∘ π.symm)
  rw [← Equiv.sum_comp π,← Equiv.sum_comp π (fun j => ‖(x ∘ π.symm) j‖^2)] at he
  simpa only [changeLabels,submatrix_apply,Function.comp_apply,π.symm_apply_apply] using (show
    (∑ i, ‖∑ j, B (π i) (π j) * (x ∘ π.symm) (π j)‖^2) ≤
      T^2 * ∑ j, ‖(x ∘ π.symm) (π j)‖^2 by
        refine le_trans (le_of_eq (sum_congr rfl ?_)) he
        intro i _
        rw [Equiv.sum_comp π (fun j => B (π i) j * (x ∘ π.symm) j)])

theorem cost_relabel (A : Matrix ι ι ℂ) (π : Perm ι) :
    cost (changeLabels A π) = cost A := by
  refine Fintype.sum_equiv (π.prodCongr π) _ _ fun p => ?_
  simp [charge,changeLabels]

omit [Fintype ι] [DecidableEq ι] in
theorem symm_norm (h : A.IsHermitian) (i j : ι) : ‖A i j‖ = ‖A j i‖ := by
  have he : star (A j i) = A i j := congrFun (congrFun h.eq i) j
  rw [← he,norm_star]

omit [DecidableEq ι] in
theorem mass_back (h : A.IsHermitian) (r : Fin k → ι) : mass r (back A r) = mass r (front A r) := by
  refine sum_congr rfl fun g _ => ?_
  by_cases hp : Pair r g
  · simp only [ite_eq_left hp,front,back,norm_prod]
    congr 1
    exact prod_congr rfl fun i _ => symm_norm h _ _
  simp [hp]

theorem system_bound (h : Bounded B (T/2)) (ht : 0 ≤ T)
    (ha : A.IsHermitian) (L : List (Fin k)) (hl : L.length ≤ spare (Fin k) ι)
    (hk : k ≤ Fintype.card ι/2) :
    ‖system A B L‖ ≤ T^L.length * exclusion (spare (Fin k) ι) L.length *
      (matchRatio (Fintype.card ι) k * cost A ^ k) := by
  have he := (mass_total A k).le.trans (edge_bound A hk)
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left he
    (by unfold exclusion; positivity)))
  rw [mul_sum]
  refine sum_le_sum fun r _ => rooted_bound h ht _ _ _ (mass_back ha r) L hl

theorem matching (h : Bounded B ((26/5)/2)) (hh : A.IsHermitian)
    (ha : ∀ i, A i i = 1) (hb : ∀ i j, i ≠ j → B i j = A i j) : Matching A (cost A) := by
  intro μ hm
  obtain ⟨hn,hs⟩ := mem_modes_iff.mp hm
  obtain ⟨k,L,hc,he,hk⟩ := schedule hs
  have hl : L.length ≤ spare (Fin k) ι := by rw [spare,Fintype.card_fin]; omega
  have hu := orbit_identity L hl (by rw [Fintype.card_fin]; exact he) hk ha hb hm
  have hp : 0 < (Fintype.card (Perm ι):ℝ) := by positivity
  have hz : 0 < (zFactor μ:ℝ) := Nat.cast_pos.mpr (zFactor_pos hm)
  have hi (π : Perm ι) := system_bound (h.relabel π) (by norm_num) (hh.submatrix π)
    L hl (show k ≤ Fintype.card ι/2 by omega)
  simp only [show ∀ π : Perm ι, A.submatrix π π = changeLabels A π from fun _ => rfl,
    cost_relabel] at hi
  have hg := (norm_sum_le _ _).trans (sum_le_sum (s := univ) (fun π _ => hi π))
  rw [hu,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast,
    sum_const,card_univ,nsmul_eq_mul] at hg
  have hx := le_of_mul_le_mul_left hg hp
  unfold cycleFactor
  dsimp only
  rw [hc,he,Nat.add_sub_cancel_left]
  rw [spare,Fintype.card_fin] at hx
  field_simp
  linarith only [hx]

end OrdinaryLieb.Walk
