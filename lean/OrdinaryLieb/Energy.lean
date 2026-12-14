module
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! The closing scalar estimate of the comparison. A single coefficient
pays for all the high cycle counts. Dilating the polynomial above the
cutoff uses its degree bound, with no differentiation. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Energy
open Finset

def rate : ℝ := 11 / 200
def cutoff (n : ℕ) : ℝ := 27 / 10 * n
def slot (E : ℝ) (a : ℕ) : ℝ := (rate * E)^a / a.factorial
def poly (D : ℕ → ℝ) (n : ℕ) (E : ℝ) : ℝ :=
  ∑ a ∈ range (n / 2 + 1), D a * slot E a
def lower (n : ℕ) (E : ℝ) : ℝ := max (rate * E) (9 / 40 * E - 91 / 200 * n)

theorem rate_pos : 0 < rate := by norm_num [rate]

variable {n a b : ℕ} {E : ℝ} {D : ℕ → ℝ}

theorem cutoff_pos (hn : 0 < n) : 0 < cutoff n := by unfold cutoff; positivity

theorem slot_nonneg (hE : 0 ≤ E) (a : ℕ) : 0 ≤ slot E a := by
  unfold slot rate; positivity

theorem slot_scale (E t : ℝ) (a : ℕ) : slot (t * E) a = t^a * slot E a := by
  rw [slot, slot, mul_left_comm, mul_pow, mul_div_assoc]

theorem slot_total (hE : 0 ≤ E) (n : ℕ) :
    ∑ a ∈ range (n / 2 + 1), slot E a ≤ Real.exp (rate * E) :=
  Real.sum_le_exp_of_nonneg (mul_nonneg rate_pos.le hE) _

/-- Only the endpoint must be tested for degrees above the reserve index. -/
structure Coefficients (n b : ℕ) (D : ℕ → ℝ) : Prop where
  index : b ≤ n / 2
  nonneg : ∀ a, a ≤ n / 2 → 0 ≤ D a
  reserve : D b ≤ 1 / 2
  bound : ∀ a, a ≤ n / 2 → D a ≤ 1 ∨
    b ≤ a ∧ D a * slot (cutoff n) a ≤ slot (cutoff n) b / n

theorem Coefficients.bound_below (h : Coefficients n b D) (hn : 0 < n)
    (hE : 0 ≤ E) (hc : E ≤ cutoff n) (ha : a ≤ n / 2) :
    D a * slot E a ≤ slot E a + slot E b / n := by
  have ht := slot_nonneg hE
  rcases h.bound a ha with h1 | ⟨hab,h2⟩
  · exact (mul_le_of_le_one_left (ht _) h1).trans
      (le_add_of_nonneg_right (div_nonneg (ht _) (Nat.cast_nonneg _)))
  apply le_add_of_nonneg_of_le (ht a)
  let t := E / cutoff n
  have hc0 := cutoff_pos hn
  have ht0 : 0 ≤ t := div_nonneg hE hc0.le
  have ht1 : t ≤ 1 := (div_le_one hc0).mpr hc
  have he : E = t * cutoff n := (div_mul_cancel₀ _ hc0.ne').symm
  rw [he, slot_scale, slot_scale, mul_left_comm, mul_div_assoc]
  exact mul_le_mul (pow_le_pow_of_le_one ht0 ht1 hab) h2
    (mul_nonneg (h.nonneg _ ha) (slot_nonneg hc0.le _)) (pow_nonneg ht0 _)

/-- Pay one n-th of a single term to each of the other indices. -/
theorem Coefficients.small (h : Coefficients n b D) (hn : 0 < n)
    (hE : 0 ≤ E) (hc : E ≤ cutoff n) :
    poly D n E ≤ Real.exp (rate * E) := by
  let s := range (n / 2 + 1)
  have hb : b ∈ s := mem_range.mpr (Nat.lt_succ_of_le h.index)
  have hsum := sum_le_sum (s := s.erase b)
    (fun i hi => h.bound_below hn hE hc
      (Nat.le_of_lt_succ (mem_range.mp (mem_of_mem_erase hi))))
  rw [sum_add_distrib, sum_const, card_erase_of_mem hb, nsmul_eq_mul,
    show s.card = n / 2 + 1 by simp [s], Nat.add_sub_cancel] at hsum
  have hpay : (↑(n / 2) : ℝ) * (slot E b / n) ≤ slot E b / 2 := by
    have hdiv : (↑(n / 2) : ℝ) ≤ (n : ℝ) / 2 := by
      simpa using (Nat.cast_div_le (α := ℝ) (m := n) (n := 2))
    refine (mul_le_mul_of_nonneg_right hdiv
      (div_nonneg (slot_nonneg hE b) (Nat.cast_nonneg _))).trans ?_
    have : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp
    exact le_rfl
  apply le_trans _ (slot_total hE n)
  unfold poly
  rw [← add_sum_erase s _ hb, ← add_sum_erase s (slot E) hb]
  linarith [mul_le_mul_of_nonneg_right h.reserve (slot_nonneg hE b)]

/-- A term of degree a grows by a factor at most exp(a(t−1)) at scale t. -/
theorem scale_bound {t : ℝ} (hE : 0 ≤ E) (ht : 1 ≤ t) (ha : a ≤ n / 2) :
    slot (t * E) a ≤ Real.exp ((n : ℝ) / 2 * (t-1)) * slot E a := by
  rw [slot_scale]
  apply mul_le_mul_of_nonneg_right _ (slot_nonneg hE a)
  have ht' : t ≤ Real.exp (t-1) := by simpa using Real.add_one_le_exp (t-1)
  refine (pow_le_pow_left₀ (by linarith : 0 ≤ t) ht' a).trans ?_
  rw [← Real.exp_natCast_mul, Real.exp_le_exp]
  have hdiv : (↑(n / 2) : ℝ) ≤ (n : ℝ) / 2 := by
    simpa using (Nat.cast_div_le (α := ℝ) (m := n) (n := 2))
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr ha).trans hdiv) (sub_nonneg.mpr ht)

theorem Coefficients.large (h : Coefficients n b D) (hn : 0 < n)
    (hc : cutoff n ≤ E) :
    poly D n E ≤ Real.exp (9 / 40 * E - 91 / 200 * n) := by
  let t := E / cutoff n
  let k := (n : ℝ) / 2 * (t-1)
  have hc0 := cutoff_pos hn
  have ht : 1 ≤ t := (one_le_div hc0).mpr hc
  have he : E = t * cutoff n := (div_mul_cancel₀ _ hc0.ne').symm
  calc
    poly D n E ≤ Real.exp k * poly D n (cutoff n) := by
      rw [he, poly, poly, mul_sum]
      apply sum_le_sum
      intro i hi
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [mul_left_comm (Real.exp k)]
      exact mul_le_mul_of_nonneg_left (scale_bound hc0.le ht hi') (h.nonneg _ hi')
    _ ≤ Real.exp k * Real.exp (rate * cutoff n) :=
      mul_le_mul_of_nonneg_left (h.small hn hc0.le le_rfl) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp, he]
      dsimp only [k, cutoff, rate]
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      nlinarith

theorem Coefficients.all (h : Coefficients n b D) (hn : 0 < n) (hE : 0 ≤ E) :
    poly D n E ≤ Real.exp (lower n E) := by
  rcases le_total E (cutoff n) with hc | hc
  · exact (h.small hn hE hc).trans (Real.exp_monotone (le_max_left _ _))
  · exact (h.large hn hc).trans (Real.exp_monotone (le_max_right _ _))

end OrdinaryLieb.Energy
