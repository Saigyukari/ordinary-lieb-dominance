module
public import OrdinaryLieb.Weights

/-! A discrete product comparison with a logarithmic remainder. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Envelope
open Real

theorem log_step {d x : ℝ} (hd : 0 ≤ d) (hu : d ≤ 0.016) (hx : 0 < 1+x) :
    log (1+x) ≤ (1+d)*x+0.016*d := by
  have ht : 0 < 1+d := by positivity
  have he := log_le_sub_one_of_pos (mul_pos hx ht)
  rw [log_mul hx.ne' ht.ne'] at he
  have hf : d - log (1+d) ≤ d^2 := by
    have hh := one_sub_inv_le_log_of_pos ht
    suffices d - (1 - (1+d)⁻¹) ≤ d^2 by linarith
    field_simp
    linarith only [show 0 ≤ d^3 by positivity]
  linarith only [he,hf,mul_le_mul_of_nonneg_left hu hd]

theorem log_end {θ x : ℝ} (hθ : 0 ≤ θ) (hu : θ ≤ 1) (hx : 0 < 1+x)
    (hc : 1+x ≤ 2.12) : log (1+x) - (1-θ)*x ≤ 0.78 := by
  rcases le_total x 0 with hv | hv
  · linarith [log_le_sub_one_of_pos hx,mul_nonpos_of_nonneg_of_nonpos hθ hv]
  have ht : 2.12 ≤ exp 0.78 := by
    rw [show (0.78:ℝ) = (16:ℕ)*0.04875 by norm_num,exp_natCast_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num)
      (add_one_le_exp 0.04875) 16)
  exact (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hu) hv)).trans
    ((log_le_iff_le_exp hx).mpr (hc.trans ht))

structure SequenceBounds (U θ ε : ℕ → ℝ) (n : ℕ) : Prop where
  start : U 0 = 1
  pos : ∀ m, m ≤ n → 0 < U m
  init : ε 0 = 0
  initθ : θ 0 = 0
  step : ∀ m, m < n → U (m+1) = U m * (1+ε m)
  step_pos : ∀ m, m < n → 0 < 1+ε m
  unit : ∀ m, m < n → 0 ≤ θ m ∧ θ m ≤ 1
  variation : ∀ m, m+1 < n → 0 ≤ θ (m+1)-θ m ∧ θ (m+1)-θ m ≤ 0.016
  pair : ∀ m, m+1 < n → (1-θ (m+1))*ε (m+1) + θ (m+1)*ε m ≤ 0
  half : ∀ m, m < n → 2*m+1 ≤ n → θ m ≤ 1/2
  cap : ∀ m, m < n → n ≤ 2*m → 1+ε m ≤ 2.12

namespace SequenceBounds
variable {U θ ε : ℕ → ℝ} {n : ℕ}

theorem budget (a : SequenceBounds U θ ε n) (k : ℕ) (hk : k < n) :
    log (U k)+(1-θ k)*ε k ≤ 0.016*θ k := by
  induction k with
  | zero => rw [a.start,a.init,a.initθ,log_one]; norm_num
  | succ k ih =>
    have hl : k < n := by omega
    obtain ⟨ha,hb⟩ := a.variation k hk
    rw [a.step _ hl,log_mul (a.pos k hl.le).ne' (a.step_pos _ hl).ne']
    linarith only [a.pair k hk,ih hl,log_step ha hb (a.step_pos _ hl)]

theorem first_half (a : SequenceBounds U θ ε n) (k : ℕ) (hk : 2*k ≤ n+1) :
    U k ≤ 1 := by
  induction k using Nat.twoStepInduction with
  | zero => exact a.start.le
  | one =>
    rw [a.step 0 (by omega),a.start,a.init]
    norm_num
  | more k ih ih' =>
    have h₁ : k+1 < n := by omega
    have h₀ : k < n := by omega
    rw [a.step _ h₁]
    rcases le_or_gt (ε (k+1)) 0 with he | he
    · exact (mul_le_of_le_one_right (a.pos _ h₁.le).le (by linarith)).trans (ih' (by omega))
    obtain ⟨ht,hu⟩ := a.unit _ h₁
    have hh := a.half _ h₁ (by omega)
    have hp := a.pair k h₁
    have hi : ε k + ε (k+1) ≤ 0 := by
      rcases ht.eq_or_lt with hz | hz
      · rw [← hz] at hp
        linarith
      apply nonpos_of_mul_nonpos_right _ hz
      linarith only [hp,mul_le_mul_of_nonneg_right hh he.le]
    have hj : (1+ε k)*(1+ε (k+1)) ≤ 1 := by nlinarith [mul_nonpos_of_nonpos_of_nonneg hi he.le,sq_nonneg (ε (k+1))]
    rw [a.step _ h₀,mul_assoc]
    exact (mul_le_of_le_one_right (a.pos _ h₀.le).le hj).trans (ih (by omega))

theorem total (a : SequenceBounds U θ ε n) (k : ℕ) (hk : k ≤ n) :
    U k ≤ exp 0.8 := by
  by_cases hh : 2*k ≤ n+1
  · exact (a.first_half _ hh).trans (one_le_exp (by norm_num))
  cases k with
  | zero => omega
  | succ k =>
    have h₀ : k < n := hk
    apply (log_le_iff_le_exp (a.pos _ hk)).mp
    rw [a.step _ h₀,log_mul (a.pos _ h₀.le).ne' (a.step_pos _ h₀).ne']
    obtain ⟨ht,hu⟩ := a.unit _ h₀
    linarith only [a.budget _ h₀,hu,
      log_end ht hu (a.step_pos _ h₀) (a.cap _ h₀ (by omega))]

end SequenceBounds
end OrdinaryLieb.Envelope
