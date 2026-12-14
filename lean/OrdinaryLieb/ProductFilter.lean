module
public import OrdinaryLieb.GramSplit

/-! The matrix word convention and placing the two commuting projections on both sides. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} [Fintype D] [DecidableEq D] {m k n : ℕ}


variable {b s : ℕ}
omit [DecidableEq D] in
theorem product_ip (V W : Fin n → D → ℂ) :
    ip (productKet V) (productKet W) = ∏ i, ip (V i) (W i) := by
  simp only [ip_eq,productKet,map_prod,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => conj (V i a) * W i a)).symm

theorem word_ip (V : Fin n → D → ℂ) {H : Matrix (Fin n) (Fin n) ℂ}
    (he : ∀ i j, H i j = ip (V j) (V i)) (g : SG n) :
    word H g = ip (run (U g) (productKet V)) (productKet V) := by
  have hh : run (U g) (productKet V) = productKet (V ∘ ⇑g⁻¹) := by
    funext i
    rw [run_U]
    exact Fintype.prod_equiv g _ _ (fun j => by simp)
  rw [hh,product_ip,word]
  exact Fintype.prod_equiv g _ _ (fun j => by simp [he])

theorem test_ip (V : Fin n → D → ℂ) {H : Matrix (Fin n) (Fin n) ℂ}
    (he : ∀ i j, H i j = ip (V j) (V i)) (x : A n) :
    (testVal false H x).re = (ip (productKet V) (run x (productKet V))).re := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [testVal,integrate_U,word_ip V he,← ip_conj]
    simp [sgn]
  | add _ _ ha hb => rw [map_add,run_add,ip_add,Complex.add_re,Complex.add_re,ha,hb]
  | smul _ _ ha => rw [map_smul,run_smul,ip_smulR,Complex.real_smul,Complex.re_ofReal_mul,
      Complex.re_ofReal_mul,ha]

omit [Fintype D] [DecidableEq D] in
theorem product_split (V : Fin (m+b) → D → ℂ) :
    productKet V = tens (productKet (V ∘ Fin.castAdd b)) (productKet (V ∘ Fin.natAdd m)) := by
  funext i
  rw [productKet,Fin.prod_univ_add];rfl

theorem filter_twice (h : m ≤ n) (μ : m.Partition) (t : ℝ) :
    filterBlock h μ * rowFilter h μ t = rowFilter h μ t := by
  rw [rowFilter_sum,mul_sum]
  exact sum_congr rfl fun ν _ => by
    rw [mul_smul_comm,strip,← mul_assoc,← (P_comm _ _).eq,mul_assoc,(filter_proj _ _).square]

theorem test_filter (V : Fin (m+b) → D → ℂ) {H : Matrix (Fin (m+b)) (Fin (m+b)) ℂ}
    (he : ∀ i j, H i j = ip (V j) (V i)) (μ : m.Partition) (t : ℝ) :
    (testVal false H (rowFilter (cut m b) μ t)).re =
      normTest (run (P μ) (productKet (V ∘ Fin.castAdd b))) (built (V ∘ Fin.natAdd m)) t := by
  rw [test_ip V he,← filter_twice,run_mul,← (filter_proj _ _).self]
  rw [← run_move,rowFilter_eq,run_mul,normalized,run_smul,ip_smulR,Complex.re_ofReal_mul,
    Nat.add_sub_cancel_left,product_split,filterBlock,run_mul,run_sym,run_tens,
    normTest,div_eq_inv_mul];rfl


theorem AllTypes.first_row {μ : m.Partition} (h : m ≤ n)
    (hw : width μ ≤ n-m) (hh : height μ ≤ s) (hs : s < n-m)
    (ht : AllTypes (n-m) s) :
    OnProducts false (rowDifference h μ s) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left] at hw hs ht
  intro H ha
  obtain ⟨W,V,he,hF⟩ := splitGram ha
  rw [rowDifference,map_sub,Complex.sub_re,sub_nonneg,Nat.add_sub_cancel_left,
    test_filter W he,test_filter W he,hF]
  exact ht.global hs hh hw (by rw [← run_mul,P_sq]) V

end OrdinaryLieb.Slots
