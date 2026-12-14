module
public import OrdinaryLieb.CycleEstimate
public import OrdinaryLieb.LogRational

/-! A finite bound for the cycle series, by deleting one distinguished
part. This automatically handles the truncation by the number of labels. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Energy
open Finset Real
variable {n a j : ℕ} {μ : Multiset ℕ} {x y : ℝ}

def extra (μ : Multiset ℕ) := μ.sum-2*μ.card
def charge (x : ℝ) (μ : Multiset ℕ) := x^extra μ/(zFactor μ : ℝ)
def G (n : ℕ) (x : ℝ) := ∑ j ∈ Icc 2 n, 2*x^(j-2)/(j:ℝ)

theorem sizes (h : μ ∈ modes (Fin n)) :
    2*μ.card ≤ μ.sum ∧ μ.sum ≤ n ∧ ∀ j ∈ μ, j ∈ Icc 2 n := by
  obtain ⟨hs,ht⟩ := mem_modes_iff.mp h
  rw [Fintype.card_fin] at hs
  have he := Multiset.card_nsmul_le_sum ht
  rw [smul_eq_mul,mul_comm] at he
  exact ⟨he,hs,fun j hj => mem_Icc.mpr ⟨ht _ hj,(Multiset.le_sum_of_mem hj).trans hs⟩⟩

theorem z_cons (j : ℕ) (μ : Multiset ℕ) :
    zFactor (j ::ₘ μ) = j*(μ.count j+1)*zFactor μ := by
  have hi : (insert j μ.toFinset) \ {j} = μ.toFinset \ {j} := by ext; simp; tauto
  have he : ∏ i ∈ (insert j μ.toFinset) \ {j}, ((j ::ₘ μ).count i).factorial =
      ∏ i ∈ μ.toFinset \ {j}, (μ.count i).factorial :=
    prod_congr hi (fun i h => by rw [Multiset.count_cons_of_ne
      (by simpa only [mem_singleton] using (mem_sdiff.mp h).2)])
  rw [zFactor,zFactor,Multiset.prod_cons,Multiset.toFinset_cons,
    prod_eq_mul_prod_sdiff_singleton j _ (by simp),he,
    prod_eq_mul_prod_sdiff_singleton (s := μ.toFinset) j _ (by
      intro hh; rw [Multiset.count_eq_zero_of_notMem (by simpa using hh),Nat.factorial_zero]),
    Multiset.count_cons_self,Nat.factorial_succ]
  ring

theorem erase_count (h : μ ∈ counts (Fin n) (a+1)) (hj : j ∈ μ) :
    μ.erase j ∈ counts (Fin n) a := by
  obtain ⟨hm,hc⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨mem_modes_iff.mpr ⟨?_,?_⟩,?_⟩
  · have hh := (mem_modes_iff.mp hm).1
    have he := congrArg Multiset.sum (Multiset.cons_erase hj)
    rw [Multiset.sum_cons] at he
    omega
  · exact fun i hi => (mem_modes_iff.mp hm).2 _ (Multiset.mem_of_mem_erase hi)
  · rw [Multiset.card_erase_of_mem hj,hc,Nat.pred_succ]

theorem charge_erase (h : μ ∈ modes (Fin n)) (hj : j ∈ μ) (x : ℝ) :
    (μ.count j:ℝ)*charge x μ = x^(j-2)/(j:ℝ)*charge x (μ.erase j) := by
  have hh := (mem_Icc.mp ((sizes h).2.2 j hj)).1
  have ht : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have he : extra μ = (j-2)+extra (μ.erase j) := by
    have h₁ := congrArg Multiset.sum (Multiset.cons_erase hj)
    rw [Multiset.sum_cons] at h₁
    have h₂ := Multiset.card_erase_of_mem hj
    rw [Nat.pred_eq_sub_one] at h₂
    have h₃ := Multiset.card_pos.mpr (show μ ≠ 0 by intro he; simp [he] at hj)
    have h₄ : 2*(μ.erase j).card ≤ (μ.erase j).sum := by
      rw [mul_comm,← smul_eq_mul]
      exact Multiset.card_nsmul_le_sum fun i hi => (mem_modes_iff.mp h).2 i
        (Multiset.mem_of_mem_erase hi)
    unfold extra; omega
  have hz : zFactor μ = j*(μ.count j)*zFactor (μ.erase j) := by
    have hz := z_cons j (μ.erase j)
    rw [← Multiset.count_cons_self,Multiset.cons_erase hj] at hz
    exact hz
  have hp : 0 < (μ.count j:ℝ) := Nat.cast_pos.mpr (Multiset.count_pos.mpr hj)
  rw [charge,charge,he,hz,pow_add,Nat.cast_mul,Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv]
  field_simp

theorem sum_erase_le (hx : 0 ≤ x) (j n a : ℕ) :
    ∑ μ ∈ counts (Fin n) (a+1), (μ.count j:ℝ)*charge x μ ≤
    (x^(j-2)/(j:ℝ))*∑ μ ∈ counts (Fin n) a, charge x μ := by
  let t := (counts (Fin n) (a+1)).filter (fun μ => j ∈ μ)
  have he : ∑ μ ∈ counts (Fin n) (a+1), (μ.count j:ℝ)*charge x μ =
      ∑ μ ∈ t, (μ.count j:ℝ)*charge x μ := by
    rw [show t = _ from rfl,sum_filter]
    refine sum_congr rfl fun μ _ => ?_
    split
    · rfl
    next h => rw [Multiset.count_eq_zero_of_notMem h,Nat.cast_zero,zero_mul]
  have hs : t.image (fun μ => μ.erase j) ⊆ counts (Fin n) a := by
    intro ν hv
    obtain ⟨μ,hμ,rfl⟩ := mem_image.mp hv
    exact erase_count (mem_filter.mp hμ).1 (mem_filter.mp hμ).2
  have hi : Set.InjOn (fun μ : Multiset ℕ => μ.erase j) t := by
    intro μ hμ ν hν hh
    exact (Multiset.cons_erase (mem_filter.mp hμ).2).symm.trans
      ((congrArg (fun s => j ::ₘ s) hh).trans (Multiset.cons_erase (mem_filter.mp hν).2))
  have hb := sum_le_sum_of_subset_of_nonneg (f := charge x) hs
    (fun _ _ _ => by unfold charge; positivity)
  rw [sum_image hi] at hb
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun μ hμ => (charge_erase (mem_filter.mp (mem_filter.mp hμ).1).1
    (mem_filter.mp hμ).2 x).le

end OrdinaryLieb.Energy
