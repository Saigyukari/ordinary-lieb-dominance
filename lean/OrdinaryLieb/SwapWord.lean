module
public import OrdinaryLieb.CentralTest

/-! Evaluating a matched swap on the orbit Gram. The two cross terms
factor through the same matrix, with conjugation on one of them. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young Matrix
open scoped Classical ComplexOrder
variable {l m n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} {g v : SG n}

theorem sgn_extend (ε : Bool) (h : m ≤ n) (g : SG m) :
    sgn ε (extend h g) = sgn ε g := by
  rw [sgn,sgn,Perm.sign_of_cycleType,extend_cycle,← Perm.sign_of_cycleType]

theorem sgn_matching {l n : ℕ} (h : m ≤ n) (e : l+n=m+m) :
    sgn true (matching l n) = (-1:ℝ)^(n-m) := by
  by_cases he : m=n
  · subst n
    have hl : l=m := by omega
    subst l
    have hx : matching m m = 1 := Equiv.ext fun i => matching_fixes _ _ _ i.isLt
    rw [hx,sgn_one,Nat.sub_self,pow_zero]
  match n with
  | 0 => omega
  | n+1 =>
    have ha : l < n := by omega
    have hs := congrArg (sgn true) (matching_step ha)
    have hx : Fin.last n ≠ marked (Nat.succ_le_succ ha.le) := fun h => ha.ne' (congrArg Fin.val h)
    have hy : sgn true (swap (Fin.last n) (marked (Nat.succ_le_succ ha.le))) = -1 := by
      simp [sgn,Perm.sign_swap hx]
    rw [sgn_mul,hy,sgn_extend,sgn_matching (show m ≤ n by omega) (by omega)] at hs
    rw [show n+1-m=n-m+1 by omega,pow_succ,← hs]
    ring
termination_by n

def prefixSlots (k : l ≤ n) := univ \ unseen k
@[simp] theorem mem_prefix (k : l ≤ n) (i : Fin n) :
    i ∈ prefixSlots k ↔ i.val < l := by simp [prefixSlots,mem_unseen]

theorem product_split (k : l ≤ m) (h : m ≤ n) (f : Fin n → ℂ) :
    ∏ i, f i = (∏ i ∈ prefixSlots (k.trans h), f i) *
      (∏ i ∈ segment k h, f i) * (∏ i ∈ unseen h, f i) := by
  have he : prefixSlots (k.trans h) = prefixSlots h \ segment k h := by
    ext i
    simp only [mem_prefix,mem_sdiff,mem_segment]
    omega
  have ht : segment k h ⊆ prefixSlots h := fun i hi =>
    (mem_prefix _ _).mpr ((mem_segment _ _ i).mp hi).2
  rw [he,prod_sdiff ht,prefixSlots,prod_sdiff (subset_univ _)]

theorem grouped_old (h : m ≤ n) (a : SG m) (hg : Inside (unseen h) g)
    {i : Fin n} (hi : i.val < m) :
    (extend h a*g)⁻¹ i = (extend h a)⁻¹ i := by
  rw [_root_.mul_inv_rev,Perm.mul_apply,← map_inv]
  exact hg.inv.fixes _ (extend_lt _ _ hi)

theorem grouped_new (h : m ≤ n) (a : SG m) {i : Fin n} (hi : i ∈ unseen h) :
    (extend h a*g)⁻¹ i = g⁻¹ i := by
  rw [_root_.mul_inv_rev,Perm.mul_apply,← map_inv,extend_out h _ ((mem_unseen _ _).mp hi)]

def coupling (l : ℕ) (h : m ≤ n) (H : Matrix (Fin n) (Fin n) ℂ) (a : SG m) (g : SG n) :=
  ∏ j ∈ unseen h, H (g⁻¹ j) ((extend h a)⁻¹ (matching l n j))

theorem matched_word (k : l ≤ m) (h : m ≤ n) (e : l+n=m+m) (ha : H.IsHermitian)
    (a b : SG m) (hg : Inside (unseen h) g) (hv : Inside (unseen h) v) :
    word H ((extend h a*g)⁻¹*matching l n*(extend h b*v)) =
    orbitGram H (prefixSlots (k.trans h)) (extend h a) (extend h b) *
      coupling l h H b g * star (coupling l h H a v) := by
  let f := fun i => H ((extend h a*g)⁻¹ (matching l n i)) ((extend h b*v)⁻¹ i)
  have hw : word H ((extend h a*g)⁻¹*matching l n*(extend h b*v)) = ∏ i, f i := by
    exact Fintype.prod_equiv (extend h b*v) _ _ fun i => by simp [f]
  rw [hw,product_split k h]
  congr 1
  · congr 1
    · refine prod_congr rfl fun i hi => ?_
      have hn := (mem_prefix _ i).mp hi
      unfold f
      rw [matching_fixes _ _ _ hn,grouped_old h a hg (hn.trans_le k),
        grouped_old h b hv (hn.trans_le k)]
    symm
    refine prod_bij (fun j _ => matching l n j)
      (fun j hj => (matching_cross _ _ e _).mpr hj) (fun _ _ _ _ ht => (matching _ _).injective ht)
      (fun i hi => ⟨_,(matching_cross' _ _ e _).mpr hi,matching_twice l i⟩) ?_
    intro j hj
    have ht := ((mem_segment _ _ _).mp ((matching_cross k h e _).mpr hj)).2
    unfold f
    rw [matching_twice,grouped_new h _ hj,grouped_old h b hv ht]
  rw [coupling,star_prod]
  refine prod_congr rfl fun j hj => ?_
  have ht := ((mem_segment _ _ _).mp ((matching_cross k h e _).mpr hj)).2
  unfold f
  rw [ha.apply,grouped_new h _ hj,grouped_old h a hg ht]

end OrdinaryLieb.Exchange
