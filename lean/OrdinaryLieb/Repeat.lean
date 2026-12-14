module
public import OrdinaryLieb.Distinct

/-! Exchange the first draw with a specified later draw. Pairing their
products via 2xy ≤ x² + y² proves the required recurrence. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Draw
open Finset Function Equiv
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : Finset ι} {k : ℕ} {w : ι → ℝ}

def twice (w : ι → ℝ) (i : Fin k) (f : Fin (k+1) → ι) :=
  w (f i.succ)*wt w (Fin.tail f)

def rot (i : Fin k) (f : Fin (k+1) → ι) := f ∘ swap 0 i.succ

omit [Fintype ι] [DecidableEq ι] in
theorem rot_twice (i : Fin k) (f : Fin (k+1) → ι) : rot i (rot i f) = f := by
  ext j
  simp [rot]

theorem rot_mem (i : Fin k) {f : Fin (k+1) → ι} (hf : f ∈ samples s (k+1)) :
    rot i f ∈ samples s (k+1) :=
  mem.mpr ⟨(mem.mp hf).1.comp (Equiv.swap 0 i.succ).injective,fun _ => (mem.mp hf).2 _⟩

omit [Fintype ι] [DecidableEq ι] in
theorem twice_amgm (hw : ∀ i, 0 ≤ w i) (i : Fin k) (f : Fin (k+1) → ι) :
    2*wt w f ≤ twice w i f + twice w i (rot i f) := by
  let z := ∏ j ∈ univ.erase i, w (f j.succ)
  have hz : 0 ≤ z := prod_nonneg (fun _ _ => hw _)
  have ha : wt w (Fin.tail f) = w (f i.succ)*z :=
    (mul_prod_erase _ (fun j : Fin k => w (f j.succ)) (mem_univ i)).symm
  have hb : wt w (Fin.tail (rot i f)) = w (f 0)*z := by
    rw [wt,← mul_prod_erase _ _ (mem_univ i)]
    congr 1
    · simp [Fin.tail,rot]
    · refine prod_congr rfl fun j hj => ?_
      have he : j.succ ≠ i.succ := fun e => (mem_erase.mp hj).1 (Fin.succ_injective _ e)
      simp [Fin.tail,rot,swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) he]
  have he : wt w f = w (f 0)*wt w (Fin.tail f) := Fin.prod_univ_succ _
  rw [he,twice,twice,ha,hb,show rot i f i.succ = f 0 by simp [rot]]
  linarith only [mul_nonneg hz (sq_nonneg (w (f 0)-w (f i.succ)))]

theorem twice_sum (s : Finset ι) (w : ι → ℝ) (i : Fin k) :
    ∑ f ∈ samples s (k+1), twice w i f = (↑(s.card-k):ℝ)*used s w i := by
  rw [sum_next,used,mul_sum]
  refine sum_congr rfl fun f hf => ?_
  simp only [twice,Fin.cons_succ,Fin.tail_cons,sum_const,nsmul_eq_mul,unused hf]

theorem one_slot (hw : ∀ i, 0 ≤ w i) (s : Finset ι) (i : Fin k) :
    total s w (k+1) ≤ (↑(s.card-k):ℝ)*used s w i := by
  have he := sum_le_sum (s := samples s (k+1)) fun f _ => twice_amgm hw i f
  have hr : (∑ f ∈ samples s (k+1), twice w i (rot i f)) =
      ∑ f ∈ samples s (k+1), twice w i f :=
    sum_bij' (fun f _ => rot i f) (fun f _ => rot i f) (fun _ => rot_mem i) (fun _ => rot_mem i)
      (fun f _ => rot_twice i f) (fun f _ => rot_twice i f) (fun _ _ => rfl)
  rw [← mul_sum,sum_add_distrib,hr,twice_sum] at he
  unfold total
  linarith only [he]

theorem rate (hw : ∀ i, 0 ≤ w i) {d : ℕ} (hd : s.card ≤ d) (hk : k ≤ d) :
    d*total s w (k+1) ≤ (↑(d-k):ℝ)*(∑ i ∈ s, w i)*total s w k := by
  have he : ∀ i : Fin k, total s w (k+1) ≤ (↑(d-k):ℝ)*used s w i := by
    intro i
    refine (one_slot hw s i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (Nat.sub_le_sub_right hd k)) ?_)
    exact sum_nonneg fun f _ => mul_nonneg (hw _) (wt_nonneg hw _)
  have hh := sum_le_sum (s := univ) (fun i _ => he i)
  rw [← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    eq_sub_of_add_eq' (split s w k).symm] at hh
  rw [Nat.cast_sub hk] at hh ⊢
  linarith only [hh]


theorem uniform (hw : ∀ i, 0 ≤ w i) {d : ℕ} (hd : s.card ≤ d) (hk : k ≤ d) :
    total s w k ≤ ((d.descFactorial k:ℝ)/(d:ℝ)^k)*(∑ i ∈ s, w i)^k := by
  induction k with
  | zero =>
    have he : samples s 0 = univ := by
      ext f
      rw [mem]
      exact iff_of_true ⟨fun _ _ _ => Subsingleton.elim _ _,fun i => Fin.elim0 i⟩ (mem_univ _)
    simp [total,he,wt]
  | succ k ih =>
    have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
    apply le_of_mul_le_mul_left _ hp
    refine (rate hw hd (show k ≤ d by omega)).trans
      ((mul_le_mul_of_nonneg_left (ih (by omega))
        (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun _ _ => hw _)))).trans_eq ?_)
    rw [Nat.descFactorial_succ,Nat.cast_mul,pow_succ,pow_succ]
    field_simp


end OrdinaryLieb.Draw
