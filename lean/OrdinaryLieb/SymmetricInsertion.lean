module
public import OrdinaryLieb.Eliminate

/-! Symmetric invariance under transport, initial subgroup embeddings
and insertion of one more label. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
open scoped Classical
variable {l m n : ℕ} {s : Finset (Fin n)} {b : Fin n} {x : A n}

theorem extend_surj (h : m ≤ n) {g : SG n} (hg : ∀ i, m ≤ i.val → g i = i) :
    ∃ k, extend h k = g := by
  have hinv (i : Fin n) (hi : m ≤ i.val) : g⁻¹ i = i := by
    rw [Perm.inv_eq_iff_eq,hg i hi]
  have hi (i : Fin m) : (g (i.castLE h)).val < m := by
    by_contra! he
    have := g.injective (hg _ he)
    rw [this] at he
    exact i.isLt.not_ge he
  have hk (i : Fin m) : (g⁻¹ (i.castLE h)).val < m := by
    by_contra! he
    have := g⁻¹.injective (hinv _ he)
    rw [this] at he
    exact i.isLt.not_ge he
  let k : SG m := {
    toFun := fun i => ⟨_,hi i⟩
    invFun := fun i => ⟨_,hk i⟩
    left_inv := fun i => Fin.ext (congrArg (@Fin.val n) (g.symm_apply_apply (i.castLE h)))
    right_inv := fun i => Fin.ext (congrArg (@Fin.val n) (g.apply_symm_apply (i.castLE h))) }
  refine ⟨k,Equiv.ext fun i => ?_⟩
  by_cases e : m ≤ i.val
  · rw [extend_out _ _ e,hg i e]
  let j : Fin m := ⟨_,lt_of_not_ge e⟩
  change extend h k (j.castLE h) = g (j.castLE h)
  rw [extend_in];rfl

def segment (k : l ≤ m) (h : m ≤ n) := (unseen k).image (Fin.castLE h)

@[simp] theorem mem_segment (k : l ≤ m) (h : m ≤ n) (i : Fin n) :
    i ∈ segment k h ↔ l ≤ i.val ∧ i.val < m := by
  rw [segment,mem_image]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨(mem_unseen k j).mp hj,j.isLt⟩
  exact fun hi => ⟨⟨_,hi.2⟩,(mem_unseen _ _).mpr hi.1,rfl⟩

theorem inside_segment (k : l ≤ m) (h : m ≤ n) {g : SG n} (hg : Inside (segment k h) g) :
    ∃ v, Inside (unseen k) v ∧ extend h v = g := by
  obtain ⟨v,rfl⟩ := extend_surj h (g := g) fun i hi => hg i (by simp [hi.not_gt])
  refine ⟨v,?_,rfl⟩
  intro i hi
  apply Fin.castLE_injective h
  rw [← extend_in]
  exact hg _ fun he => hi ((mem_unseen _ _).mpr ((mem_segment _ _ _).mp he).1)

theorem extend_inside (k : l ≤ m) (h : m ≤ n) {v : SG m} (hv : Inside (unseen k) v) :
    Inside (segment k h) (extend h v) := by
  intro i hi
  by_cases he : m ≤ i.val
  · exact extend_out h v he
  let j : Fin m := ⟨_,lt_of_not_ge he⟩
  have hj : j ∉ unseen k := fun a => hi (mem_image.mpr ⟨j,a,rfl⟩)
  change extend h v (j.castLE h) = j.castLE h
  rw [extend_in,hv j hj]

theorem incl_sym_fix (h : m ≤ n) (s : Finset (Fin m))
    (hc : ∀ g, Inside s g → U (extend h g)*x=x) :
    incl h (symmOn s)*x=x := by
  rw [symmOn,map_smul,map_sum,smul_mul_assoc,sum_mul,
    sum_congr rfl (fun g hg => (congrArg (·*x) (incl_U h g)).trans (hc g (mem_groupOn.mp hg))),sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (groupOn_pos s).ne']

theorem insert_shift (hb : b ∈ s)
    (hx : ∀ g, Inside (s.erase b) g → U g*x=x)
    {g : SG n} (hg : Inside s g) {j : Fin n} (hj : j ∈ s) :
    U g * (U (swap b j) * x) = U (swap b (g j)) * x := by
  let v := swap b (g j)
  have hv : Inside (s.erase b) (v*g*swap b j) := by
    have hh := ((Inside.swap hb (hg.stay hj)).mul hg).mul (Inside.swap hb hj)
    intro i hi
    by_cases he : i = b
    · simp [he,v]
    exact hh _ (fun ht => hi (mem_erase.mpr ⟨he,ht⟩))
  have he := congrArg (U v * ·) (hx _ hv)
  have hs : U v*U v = 1 := by rw [← map_mul,swap_mul_self,map_one]
  simp only [map_mul,mul_assoc,← mul_assoc (U v) (U v),hs,one_mul] at he
  exact he

theorem insert_sum (hb : b ∈ s) (hx : ∀ g, Inside (s.erase b) g → U g*x=x) :
    (∑ j ∈ s, U (swap b j))*x = (s.card:ℝ) • (symmOn s*x) := by
  let y := ∑ j ∈ s, U (swap b j)*x
  have he : symmOn s*y=y := by
    apply sym_fix_left
    intro g hg
    unfold y
    rw [mul_sum]
    refine sum_bij (fun j _ => g j) (fun _ hj => hg.stay hj)
      (fun _ _ _ _ e => g.injective e) ?_ (fun _ hj => insert_shift hb hx hg hj)
    exact fun j hj => ⟨g⁻¹ j,hg.inv.stay hj,g.apply_symm_apply j⟩
  rw [sum_mul,show (∑ j ∈ s, U (swap b j)*x) = y from rfl,← he]
  unfold y
  rw [mul_sum,sum_congr rfl (fun j hj => by rw [← mul_assoc,sym_right (Inside.swap hb hj)]),
    sum_const,Nat.cast_smul_eq_nsmul]

theorem insert_field (hb : b ∈ s) (hx : ∀ g, Inside (s.erase b) g → U g*x=x) :
    (∑ j ∈ s, T b j)*x = (s.card:ℝ) • (symmOn s*x) - x := by
  have he : (∑ j ∈ s, U (swap b j)) = (∑ j ∈ s, T b j)+1 := by
    rw [← sum_erase_add _ _ hb,← sum_erase_add s (T b) hb,T_diag,add_zero,show swap b b = (1 : SG n) from swap_self _,map_one]
    exact congrArg (· + 1) (sum_congr rfl fun _ hj => (T_swap (Ne.symm (mem_erase.mp hj).1)).symm)
  have hh := insert_sum hb hx
  rw [he,add_mul,one_mul] at hh
  exact eq_sub_of_add_eq hh

end OrdinaryLieb.Exchange
