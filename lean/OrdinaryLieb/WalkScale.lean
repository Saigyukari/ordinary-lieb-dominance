module
public import OrdinaryLieb.WalkIdentity

/-! The extremal bias is explicit even with no free labels. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Walk
open Energy Real
variable {l N : ℕ} {a b : ℝ}

theorem scale_sq (h : l ≤ N) (a b : ℝ) :
    (2^l * scale a b N N l)^2 = (2*a^2)^(N+l)*(2*b^2)^(N-l) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [scale,Nat.sub_self,Nat.add_sub_cancel_left,Nat.zero_add,mul_pow,pow_add]
  ring

theorem weights (h : l ≤ N) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a^2+b^2 = 1 ∧
      (2^l*scale a b N N l)*exclusion N l = 1 := by
  by_cases hz : N = 0
  · obtain rfl : l = 0 := by omega
    subst N
    exact ⟨1,0,by norm_num [scale,exclusion]⟩
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
  let a := √(((N:ℝ)+l)/(2*N))
  let b := √(((N-l:ℕ):ℝ)/(2*N))
  have ha : 0 ≤ a := sqrt_nonneg _
  have hb : 0 ≤ b := sqrt_nonneg _
  have he : a^2 = ((N:ℝ)+l)/(2*N) := sq_sqrt (by positivity)
  have hf : b^2 = ((N-l:ℕ):ℝ)/(2*N) := sq_sqrt (by positivity)
  refine ⟨a,b,ha,hb,?_,?_⟩
  · rw [he,hf,Nat.cast_sub h]; field_simp; ring
  have hn : 0 < ((N-l:ℕ):ℝ)^(N-l) := by
    rcases eq_or_lt_of_le h with h'|h'
    · simp [h']
    exact pow_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt h')) _
  apply (sq_eq_sq₀ (by unfold scale exclusion; positivity) zero_le_one).mp
  rw [mul_pow,one_pow,scale_sq h,he,hf,exclusion,sq_sqrt (by positivity)]
  rw [show 2*(((N:ℝ)+l)/(2*N)) = (N+l:ℝ)/N by field_simp,
    show 2*(((N-l:ℕ):ℝ)/(2*N)) = ((N-l:ℕ):ℝ)/N by field_simp,div_pow,div_pow,
    div_mul_div_comm,← pow_add,show N+l+(N-l) = 2*N by omega]
  field_simp

end OrdinaryLieb.Walk
