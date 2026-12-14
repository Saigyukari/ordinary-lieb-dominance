module
public import OrdinaryLieb.ProductFilter

/-! The one-site support of a symmetric product of nonzero vectors.
A vector perpendicular to every one-site slice is perpendicular to all the factors. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} [Fintype D] {m n b : ℕ}

theorem common_test (V : Fin n → D → ℂ) (hn : ∀ i, ip (V i) (V i) ≠ 0) :
    ∃ r : D → ℂ, ∀ i, ip (V i) r ≠ 0 := by
  suffices ∀ s : Finset (Fin n), ∃ r : D → ℂ, ∀ i ∈ s, ip (V i) r ≠ 0 by
    simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert j s hj ih =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨t,ht⟩ := Finset.exists_notMem ((insert j s).image fun i =>
      -ip (V i) r / ip (V i) (V j))
    refine ⟨r + t • V j, fun i hi => ?_⟩
    rw [ip_add,ip_smul]
    intro hx
    by_cases he : ip (V i) (V j) = 0
    · rw [he,mul_zero,add_zero] at hx
      rcases mem_insert.mp hi with h|h
      · exact hn j (h ▸ he)
      exact hr i h hx
    apply ht
    exact mem_image.mpr ⟨i,hi,(div_eq_iff he).mpr (by linear_combination -hx)⟩

theorem built_power_ip (V : Fin n → D → ℂ) (v : D → ℂ) :
    ip (built V) (power v n) = ∏ i, ip (V i) v := by
  have he : built V = (n.factorial : ℂ)⁻¹ • ∑ g : SG n, productKet (V ∘ ⇑g⁻¹) := by
    funext i
    simp only [built,sym,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,re_product]
  have ha (g : SG n) : ip (productKet (V ∘ ⇑g⁻¹)) (power v n) = ∏ i, ip (V i) v := by
    change ip _ (productKet (fun _ : Fin n => v)) = _
    rw [product_ip]
    exact Equiv.prod_comp (g⁻¹ : SG n) (fun i => ip (V i) v)
  rw [he,ip_smul_left,ip_sum_left]
  simp only [ha,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,
    map_inv₀,map_natCast,inv_mul_cancel_left₀ (by positivity : (n.factorial:ℂ) ≠ 0)]


omit [Fintype D] in
theorem expand_power (r u : D → ℂ) (t : ℂ) (n : ℕ) :
    power (r + t • u) n =
      ∑ s ∈ (univ : Finset (Fin n)).powerset,
        productKet (fun i => if i ∈ s then t • u else r) := by
  funext w
  rw [add_comm]
  simp only [power,Pi.add_apply,prod_add,Finset.sum_apply,productKet]
  refine sum_congr rfl fun s _ => ?_
  simp only [ite_apply,prod_ite,filter_mem_eq_inter,univ_inter]
  rw [filter_notMem_eq_sdiff]

variable [DecidableEq D]

theorem orthogonal_slot {y : Ket (m+1) D} (hy : Boson y)
    {u : D → ℂ} (hu : contract (power u 1) y = 0)
    (W : Fin (m+1) → D → ℂ) (i : Fin (m+1)) (t : ℂ) (he : W i = t • u) :
    ip y (productKet W) = 0 := by
  let g : SG (m+1) := swap (Fin.natAdd m (0 : Fin 1)) i
  have ha : ∀ j : Fin 1, (W ∘ ⇑g⁻¹ ∘ Fin.natAdd m) j = t • u := by
    intro j
    rw [Subsingleton.elim j 0]
    simpa [g] using he
  have hf : productKet ((W ∘ ⇑g⁻¹) ∘ Fin.natAdd m) = t • power u 1 := by
    funext w
    rw [productKet,Fin.prod_univ_one,Pi.smul_apply,power,Fin.prod_univ_one]
    exact congrFun (ha 0) (w 0)
  have hk : productKet (W ∘ ⇑g⁻¹) = run (U g) (productKet W) := by
    funext w
    rw [run_U,re_product]
  have hb : run (U g⁻¹) y = y := by funext w;rw [run_U,hy _ _]
  rw [← ip_conj,← hb,← dag_U,← run_move,← hk,product_split,hf,
    ← ip_contract,contract_smul,hu,smul_zero,ip_zero,map_zero]


/-- The one-site reduced state of a symmetric product has the same support
as the family of nonzero input vectors. This is the difficult inclusion. -/
theorem slice_support {V : Fin (m+1) → D → ℂ} (hn : ∀ i, ip (V i) (V i) ≠ 0)
    {u : D → ℂ} (hu : contract (power u 1) (built V) = 0) (i : Fin (m+1)) :
    ip (V i) u = 0 := by
  obtain ⟨r,hr⟩ := common_test V hn
  have h (t : ℂ) : ∏ j, ip (V j) (r+t • u) = ∏ j, ip (V j) r := by
    rw [← built_power_ip,← built_power_ip,expand_power,ip_sum,
      sum_eq_single_of_mem ∅ (by simp)]
    · simp only [notMem_empty,ite_false]
      rfl
    intro s _ hs
    obtain ⟨j,hj⟩ := ne_empty_iff_nonempty.mp hs
    exact orthogonal_slot (Boson.sym _) hu _ j t (ite_eq_left hj)
  by_contra hne
  have hi : ip (V i) (r + (-ip (V i) r / ip (V i) u) • u) = 0 := by
    rw [ip_add,ip_smul,div_mul_cancel₀ _ hne,add_neg_cancel]
  exact prod_ne_zero_iff.mpr (fun j _ => hr j)
    ((h _).symm.trans (prod_eq_zero (mem_univ i) hi))

omit [Fintype D] [DecidableEq D] in
theorem one_probe (w : Ket 1 D) : ∃ u, w = power u 1 := by
  refine ⟨fun a => w (fun _ => a),?_⟩
  funext j
  rw [power,Fin.prod_univ_one]
  exact congrArg w (funext fun x => congrArg j (Subsingleton.elim _ _))

theorem cross_of_zero {W : Fin (m+1) → D → ℂ} {V : Fin (b+1) → D → ℂ}
    (hw : ∀ i, ip (W i) (W i) ≠ 0) (hv : ∀ i, ip (V i) (V i) ≠ 0)
    (h : cutTest (built W) (built V) = 0) (i : Fin (m+1)) (j : Fin (b+1)) :
    ip (V j) (W i) = 0 := by
  refine slice_support hv ?_ j
  funext a
  have hk := (sum_eq_zero_iff_of_nonneg (fun _ _ => energy_nonneg _)).mp h a (mem_univ a)
  have ha := ip_zero_iff.mp hk
  obtain ⟨u,hu⟩ := one_probe (slice (k:=1) (built V) a)
  rw [hu] at ha
  change ip (power (W i) 1) (slice (built V) a) = 0
  rw [hu,ip_power,pow_one]
  exact slice_support hw ha i


theorem cross_pos {W : Fin m → D → ℂ} {V : Fin b → D → ℂ}
    (hw : ∀ i, ip (W i) (W i) ≠ 0) (hv : ∀ i, ip (V i) (V i) ≠ 0)
    (i : Fin m) (j : Fin b) (h : ip (V j) (W i) ≠ 0) :
    0 < B (built W) V 1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 from (Fin.pos i).ne')
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 from (Fin.pos j).ne')
  apply pos_of_mul_pos_right _ (by positivity : 0 ≤ ((m+1).factorial:ℝ))
  rw [B_average]
  refine mul_pos (by simp; positivity) ?_
  apply sum_pos'
  · exact fun _ _ => sum_nonneg (fun _ _ => energy_nonneg _)
  refine ⟨1,mem_univ _,?_⟩
  rw [map_one,run_one]
  exact lt_of_le_of_ne (sum_nonneg fun _ _ => energy_nonneg _)
    fun hz => h (cross_of_zero hw hv hz.symm i j)

end OrdinaryLieb.Slots
