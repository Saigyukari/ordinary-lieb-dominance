module
public import OrdinaryLieb.ProbeCost

/-! Reading the same Newton coefficients in both positive decompositions. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m k n p r b q l : ℕ}


def Δ : Module.End ℝ (ℝ → ℝ) where
  toFun f z := f (z+1) - f z
  map_add' := by intro f g;funext z;simp;ring
  map_smul' := by intro a f;funext z;simp [mul_sub]

def atZero (n : ℕ) : (ℝ → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj 0).comp (Δ^n)
def read (b j : ℕ) : (ℝ → ℝ) →ₗ[ℝ] ℝ :=
  (b.factorial:ℝ)⁻¹ • atZero (b-j)
def basis (j : ℕ) : ℝ → ℝ := (fun z => falling z j)

theorem diff_basis (k : ℕ) : Δ (basis (k+1)) = ((k:ℝ)+1) • basis k := by
  funext z
  change falling (z+1) (k+1) - falling z (k+1) = _ * falling z k
  rw [fall_split _ (show 1≤k+1 by omega),Nat.add_sub_cancel,Nat.cast_one,add_sub_cancel_right,
    falling_succ,falling_zero,falling_succ]
  push_cast;ring

theorem atZero_succ (n : ℕ) (f : ℝ → ℝ) : atZero (n+1) f = atZero n (Δ f) := by
  simp only [atZero,LinearMap.comp_apply,pow_succ,mul_apply_eq_comp]
theorem atZero_zero (f : ℝ → ℝ) : atZero 0 f = f 0 := by simp [atZero]

theorem atZero_basis (n k : ℕ) :
    atZero n (basis k) = if n=k then (k.factorial:ℝ) else 0 := by
  induction n generalizing k with
  | zero =>
    rw [atZero_zero]
    cases k with
    | zero => simp [basis]
    | succ k =>
      simp only [basis,Nat.zero_ne_add_one,ite_false]
      exact prod_eq_zero (mem_range.mpr (Nat.succ_pos k)) (by simp)
  | succ n ih =>
    rw [atZero_succ]
    cases k with
    | zero => rw [show Δ (basis 0) = 0 by funext z;simp [basis,Δ],map_zero,ite_eq_right (by omega)]
    | succ k =>
      simp only [diff_basis,map_smul,ih,smul_eq_mul, Nat.add_left_inj,Nat.factorial_succ]
      split <;> simp

theorem read_basis {j : ℕ} (hj : j ≤ b) (k : ℕ) :
    read b j (basis k) =
      if b-j=k then (b.descFactorial j:ℝ)⁻¹ else 0 := by
  simp only [read,LinearMap.smul_apply,atZero_basis,smul_eq_mul]
  split
  next he =>
    subst k
    rw [← Nat.factorial_mul_descFactorial hj,Nat.cast_mul]
    have hh : 0 < (b.descFactorial j:ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hj)
    field_simp
  rw [mul_zero]


theorem raw_sum (a : ℕ → ℝ) : raw b a =
    ∑ j ∈ range (b+1), ((b.descFactorial j:ℝ) * a j) • basis (b-j) := by
  funext z
  simp only [raw,basis,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem read_raw {j : ℕ} (hj : j ≤ b) (a : ℕ → ℝ) : read b j (raw b a) = a j := by
  rw [raw_sum,map_sum,sum_eq_single_of_mem j (mem_range.mpr (by omega)),map_smul,smul_eq_mul,
    read_basis hj,ite_eq_left rfl]
  · have hh : 0 < (b.descFactorial j:ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hj)
    field_simp
  intro i hi hn
  have := mem_range.mp hi
  rw [map_smul,read_basis hj,ite_eq_right (by omega),smul_zero]

theorem read_mixed {y : Ket m (Fin b)} {V : Fin b → Fin b → ℂ}
    {j : ℕ} (hj : j ≤ b) :
    read b j (mixed y (built V)) = B y V j := by
  rw [show mixed y (built V) = raw b (B y V) from (funext (raw_B V y)).symm,read_raw hj]

theorem atZero_top {f : ℝ → ℝ} (h : ∀ i : ℕ, i < r → f i = 0) :
    atZero r f = f r := by
  induction r generalizing f with
  | zero => rw [atZero_zero,Nat.cast_zero]
  | succ r ih =>
    rw [atZero_succ,ih]
    · change f ((r:ℝ)+1) - f r = _
      rw [h r (by omega),sub_zero,Nat.cast_add,Nat.cast_one]
    intro i hi
    change f ((i:ℝ)+1) - f i = _
    rw [← Nat.cast_succ,h (i+1) (by omega),h i (by omega),sub_zero]

theorem fall_small {i r : ℕ} (hi : i < r) : falling i r = 0 :=
  prod_eq_zero (mem_range.mpr hi) (sub_self _)

end OrdinaryLieb.Spectral
