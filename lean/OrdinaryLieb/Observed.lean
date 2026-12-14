module
public import OrdinaryLieb.Parseval

/-! Split a field into the observed and unobserved labels. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
variable {m n : ℕ}

def marked (h : m+1 ≤ n) := (Fin.last m).castLE h
@[simp] theorem val_marked (h : m+1 ≤ n) : (marked h).val = m := rfl

def unseen (h : m ≤ n) : Finset (Fin n) := univ \ univ.image (Fin.castLE h)
theorem mem_unseen (h : m ≤ n) (i : Fin n) : i ∈ unseen h ↔ m ≤ i.val := by
  rw [unseen,mem_sdiff]
  constructor
  · intro hi
    exact le_of_not_gt fun ht => hi.2 (mem_image.mpr ⟨⟨_,ht⟩,mem_univ _,rfl⟩)
  refine fun he => ⟨mem_univ _, ?_⟩
  rintro hm
  obtain ⟨j,_,rfl⟩ := mem_image.mp hm
  exact not_lt.mpr he j.isLt

theorem card_unseen (h : m ≤ n) : (unseen h).card = n-m := by
  rw [unseen,card_sdiff_of_subset (subset_univ _),card_image_of_injective _ (Fin.castLE_injective h),
    card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]

theorem sum_split {M : Type*} [AddCommMonoid M] (h : m ≤ n) (f : Fin n → M) :
    (∑ i, f i) = (∑ i ∈ unseen h, f i) + ∑ i : Fin m, f (i.castLE h) := by
  rw [unseen,← sum_image (s := univ) (g := Fin.castLE h) (f := f) (Fin.castLE_injective h).injOn,
    sum_sdiff (subset_univ _)]

theorem sum_tail (h : m ≤ n) {i : Fin n} {f : Fin n → ℝ}
    (hf : ∀ j, m ≤ j.val → f j = f i) :
    ∑ j ∈ unseen h, f j = (n-m:ℝ) * f i := by
  rw [sum_congr rfl (fun j hj => hf j ((mem_unseen h j).mp hj)),
    sum_const,card_unseen,nsmul_eq_mul,Nat.cast_sub h]

/-- Covariance under relabelling, written as an intertwining identity. -/
def Cov (f : Fin n → A n) : Prop := ∀ (g : SG n) i, U g * f i = f (g i) * U g

theorem Cov.Z : Cov (Exchange.Z (n := n)) := U_Z

theorem Cov.const (a : ℝ) : Cov (fun _ : Fin n => a • (1 : A n)) :=
  fun _ _ => by rw [mul_smul_comm,smul_mul_assoc,mul_one,one_mul]

theorem Cov.one : Cov (fun _ : Fin n => (1 : A n)) := fun _ _ => by rw [mul_one,one_mul]

theorem Cov.mul {f g : Fin n → A n} (hf : Cov f) (hg : Cov g) :
    Cov (fun i => f i * g i) :=
  fun σ i => by rw [← mul_assoc,hf,mul_assoc,hg,← mul_assoc]

theorem Cov.add {f g : Fin n → A n} (hf : Cov f) (hg : Cov g) :
    Cov (fun i => f i + g i) := fun σ i => by rw [mul_add,hf,hg,add_mul]

theorem Cov.sub {f g : Fin n → A n} (hf : Cov f) (hg : Cov g) :
    Cov (fun i => f i - g i) := fun σ i => by rw [mul_sub,hf,hg,sub_mul]

theorem Cov.sum {f : Fin n → A n} (hf : Cov f) (x : A n) : Commute (∑ i, f i) x := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    change (∑ i, f i) * U g = U g * ∑ i, f i
    rw [mul_sum,sum_mul]
    exact (Fintype.sum_equiv g _ _ (hf g)).symm
  | add _ _ hx hy => exact hx.add_right hy
  | smul _ _ hx => exact hx.smul_right _

theorem Cov.outside {f : Fin n → A n} (hf : Cov f) (h : m ≤ n) {i : Fin n}
    (hi : m ≤ i.val) (x : A m) : Commute (f i) (incl h x) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    change f i * incl h (U g) = incl h (U g) * f i
    rw [incl_U,hf,extend_out h _ hi]
  | add _ _ hx hy => rw [map_add]; exact hx.add_right hy
  | smul _ _ hx => rw [map_smul]; exact hx.smul_right _

theorem tr_transport (Λ : n.Partition) (x y z : A n) (g : SG n)
    (hx : Commute x (U g)) (e : U g * y = z * U g) : tr Λ (x*y) = tr Λ (x*z) := by
  calc
    _ = tr Λ ((x*y) * (U g⁻¹ * U g)) := by rw [← map_mul,inv_mul_cancel,map_one,mul_one]
    _ = _ := by
      rw [← mul_assoc,tr_comm _ _ (U g),← mul_assoc,← mul_assoc,← hx.eq,
        mul_assoc x,e,mul_assoc, mul_assoc z,← map_mul, mul_inv_cancel,map_one,mul_one]

theorem tr_exchange (Λ : n.Partition) {x : A n} (i j : Fin n)
    (hx : Commute x (T i j)) {f : Fin n → A n} (hf : Cov f) :
    tr Λ (x*f i) = tr Λ (x*f j) := by
  by_cases h : i = j
  · rw [h]
  rw [T_swap h] at hx
  exact tr_transport Λ _ _ _ _ hx (by rw [hf,swap_apply_left])

theorem tr_sum (Λ : n.Partition) {f : Fin n → A n} (hf : Cov f) (i : Fin n) :
    tr Λ (∑ j, f j) = (n : ℝ) * tr Λ (f i) := by
  have e (j : Fin n) : tr Λ (f j) = tr Λ (f i) := by
    simpa only [one_mul] using tr_exchange Λ j i (Commute.one_left _) hf
  rw [map_sum]
  simp only [e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem T_with_incl (h : m ≤ n) (i j : Fin m) {x : A m} (hc : ∀ y, Commute x y) :
    Commute (incl h x) (T (i.castLE h) (j.castLE h)) := by
  rw [← incl_T]
  exact (hc _).map _

theorem J_inside (h : m+1 ≤ n) :
    ∑ i : Fin (m+1), T (marked h) (i.castLE h) = incl h (J m) := by
  rw [J,Z,map_sum]
  exact sum_congr rfl fun i _ => (incl_T h _ _).symm

def Y (h : m+1 ≤ n) : A n := Z (marked h) - incl h (J m)

theorem Y_sum (h : m+1 ≤ n) :
    Y h = ∑ j ∈ unseen h, T (marked h) j := by
  rw [Y,Z,sum_split h,J_inside,add_sub_cancel_right]

end OrdinaryLieb.Exchange
