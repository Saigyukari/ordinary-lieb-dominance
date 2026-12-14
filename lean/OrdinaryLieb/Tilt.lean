module
public import OrdinaryLieb.Region

/-! Tilt the scaled coefficients. The generating polynomial of the
actual coefficients, multiplied by its binomial factor, is exactly the
return statistic. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Tilt
open Finset Young Envelope Growth Real
variable {n m : ℕ} {s : ℝ} {b : ℕ → ℝ}

def rad (n : ℕ) (s : ℝ) := s/(1-s/n)
def term (n : ℕ) (b : ℕ → ℝ) (s : ℝ) (i : ℕ) := b i * rad n s ^ i / i.factorial
def Z (n : ℕ) (b : ℕ → ℝ) (s : ℝ) := ∑ i ∈ range (n+1), term n b s i
def value (n : ℕ) (b : ℕ → ℝ) (s : ℝ) := (1-s/n)^n * Z n b s
def F (n : ℕ) (b : ℕ → ℝ) (s : ℝ) := n*log (1-s/n) + log (Z n b s)
def prob (n : ℕ) (b : ℕ → ℝ) (s : ℝ) (i : ℕ) := term n b s i / Z n b s
def av (n : ℕ) (b : ℕ → ℝ) (s : ℝ) (f : ℕ → ℝ) :=
  ∑ i ∈ range (n+1), prob n b s i * f i
def count (i : ℕ) : ℝ := i
def μ (n : ℕ) (b : ℕ → ℝ) (s : ℝ) := av n b s count

structure Law (n : ℕ) (b : ℕ → ℝ) : Prop where
  start : b 0 = 1
  pos : ∀ i, i ≤ n → 0 < b i

structure Sample (n : ℕ) (s : ℝ) : Prop where
  nonneg : 0 ≤ s
  lt : s < n

theorem Sample.size (h : Sample n s) : 0 < (n:ℝ) := h.nonneg.trans_lt h.lt

theorem Sample.left (h : Sample n s) : 0 < 1-s/n :=
  sub_pos.mpr ((div_lt_one h.size).mpr h.lt)

theorem Sample.rad (h : Sample n s) : 0 ≤ Tilt.rad n s := div_nonneg h.nonneg h.left.le

@[simp] theorem term_zero (n : ℕ) (b : ℕ → ℝ) (s : ℝ) : term n b s 0 = b 0 := by
  simp [term]

@[simp] theorem Z_zero (n : ℕ) (b : ℕ → ℝ) : Z n b 0 = b 0 := by
  rw [Z,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.zero_lt_succ _)),term_zero]
  exact fun i _ hi => by simp [term,rad,zero_pow hi]

theorem Law.F_zero (a : Law n b) : F n b 0 = 0 := by simp [F,a.start]

theorem μ_zero (n : ℕ) (b : ℕ → ℝ) : μ n b 0 = 0 := by
  unfold μ av
  apply sum_eq_zero
  intro i _
  cases i <;> simp [prob,count,term,rad]

theorem Law.term_nonneg (a : Law n b) (h : Sample n s) {i : ℕ} (hi : i ≤ n) :
    0 ≤ term n b s i :=
  div_nonneg (mul_nonneg (a.pos i hi).le (pow_nonneg h.rad _)) (by positivity)

theorem Law.Z_pos (a : Law n b) (h : Sample n s) : 0 < Z n b s := by
  refine sum_pos' (fun i hi => a.term_nonneg h (Nat.le_of_lt_succ (mem_range.mp hi)))
    ⟨0,mem_range.mpr (Nat.zero_lt_succ n),?_⟩
  rw [term_zero,a.start]
  norm_num

theorem Law.prob_nonneg (a : Law n b) (h : Sample n s) {i : ℕ} (hi : i ≤ n) :
    0 ≤ prob n b s i := div_nonneg (a.term_nonneg h hi) (a.Z_pos h).le

theorem Law.total (a : Law n b) (h : Sample n s) :
    ∑ i ∈ range (n+1), prob n b s i = 1 := by
  rw [show prob n b s = fun i => term n b s i / Z n b s from rfl,← sum_div]
  exact div_self (a.Z_pos h).ne'

theorem Law.value_pos (a : Law n b) (h : Sample n s) :
    0 < value n b s := mul_pos (pow_pos h.left _) (a.Z_pos h)

theorem Law.log_value (a : Law n b) (h : Sample n s) :
    log (value n b s) = F n b s := by
  rw [value,log_mul (pow_pos h.left _).ne' (a.Z_pos h).ne',log_pow,F]

theorem actual_law (Λ : n.Partition) : Law n (actual Λ) :=
  ⟨actual_zero _,fun _ => actual_pos _⟩

theorem return_term (Λ : n.Partition) (h : Sample n s) (hm : m ≤ n) :
    keepProb n (s/n) m * R Λ m = (1-s/n)^n * term n (actual Λ) s m := by
  have hl := h.left
  have ht := h.size
  rw [keepProb,term,actual,rad,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,show (1-s/n)^n = (1-s/n)^(n-m)*(1-s/n)^m by
      rw [← pow_add,Nat.sub_add_cancel hm]]
  have hs := h.lt
  have := sub_pos.mpr hs
  simp only [div_pow]
  field_simp

theorem return_eq (Λ : n.Partition) (h : Sample n s) :
    returns (S Λ) (s/n) = value n (actual Λ) s := by
  rw [returns_binomial,value,Z,mul_sum]
  exact sum_congr rfl fun _ hm => return_term Λ h (Nat.le_of_lt_succ (mem_range.mp hm))

end OrdinaryLieb.Tilt
