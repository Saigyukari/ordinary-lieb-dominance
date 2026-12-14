module
public import OrdinaryLieb.ActualTail

/-! Bounds on the log of the actual return statistic at the six ranges. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Tilt
open Envelope Envelope.Profile Young Growth Finset Real LogBound
variable {p : Profile} {n h w : ℕ} {Λ : n.Partition} {z s r u l x : ℝ}

theorem Law.compare (a : Law n (actual Λ)) (_b : Law n (p.trial h n)) (q : Sample n s)
    (e : Z n (actual Λ) s * exp (-l) ≤ Z n (p.trial h n) s) :
    F n (actual Λ) s ≤ F n (p.trial h n) s + l := by
  have he := log_le_log (mul_pos (a.Z_pos q) (exp_pos _)) e
  rw [log_mul (a.Z_pos q).ne' (exp_pos _).ne',log_exp] at he
  unfold F
  linarith only [he]

theorem global_cost (a : Window Λ h w) (f : Fits p n h w z) (d : Listed p)
    (q : Sample n s) : F n (actual Λ) s ≤ F n (p.trial h n) s + 0.8 := by
  have b : Instance p n h := ⟨d.checked,_,_,f⟩
  apply (actual_law Λ).compare b.law q
  rw [Z,Z,sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hh := (d.comparison f a (Nat.le_of_lt_succ (mem_range.mp hi))).1
  rw [term,term,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh (pow_nonneg q.rad _))
    (Nat.cast_nonneg _)).trans_eq ?_
  ring

theorem half_cost (a : Window Λ h w) (f : Fits p n h w z) (d : Listed p)
    (q : Sample n s) (ce : Chernoff r u x l)
    (e : s*p.cap ≤ r*(minSize p-s)*(1+p.z₀)) :
    F n (actual Λ) s ≤ F n (p.trial h n) s + l := by
  have b : Instance p n h := ⟨d.checked,_,_,f⟩
  have hn := (f.area d.checked.valid).trans (f.n_bounds d.checked.valid).1
  have hh := ((poisson a f d.checked q ce.1 e).half ce.2.1).trans (ce.fraction hn)
  have h₀ := (actual_law Λ).Z_pos q
  have ht := (actual_law Λ).total q
  apply (actual_law Λ).compare b.law q
  have hp : exp (-l) ≤ ∑ i ∈ range (n+1), (prob n (actual Λ) s i -
      (if 2*i ≤ n then 0 else prob n (actual Λ) s i)) := by
    rw [sum_sub_distrib,ht]
    linarith only [hh]
  refine le_trans (mul_le_mul_of_nonneg_left hp h₀.le) ?_
  rw [mul_sum]
  conv_rhs => rw [Z]
  refine sum_le_sum fun i hi => ?_
  have hq := Nat.le_of_lt_succ (mem_range.mp hi)
  split
  next h₁ =>
    rw [sub_zero,prob,mul_div_cancel₀ _ h₀.ne',term,term]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((d.comparison f a hq).2 (by omega)) (pow_nonneg q.rad _)) (Nat.cast_nonneg _)
  · rw [sub_self,mul_zero]
    exact b.law.term_nonneg q hq

theorem constants (d : Listed p) :
    33*p.cap ≤ 0.31*(minSize p-33)*(1+p.z₀) ∧
    40*p.cap ≤ 0.39*(minSize p-40)*(1+p.z₀) := by
  cases d <;> norm_num [cap,minSize,H₀,line1,line2,line3,line4,line5,line6,line7,line8,line9,line10]

theorem one_tail : Chernoff 0.31 1.6 0.4 0.02 := by
  norm_num [Chernoff,low,LogBound.up,LogBound.P,LogBound.Q]

theorem few_tail : Chernoff 0.39 1.28 0.14 0.15 := by
  norm_num [Chernoff,low,LogBound.up,LogBound.P,LogBound.Q]

def Bound (Λ : n.Partition) (s l : ℝ) :=
  Sample n s ∧ returns (S Λ) (s/n) ≤ exp l

theorem bound (q : Sample n s) (ht : F n (actual Λ) s ≤ l) : Bound Λ s l := by
  refine ⟨q,?_⟩
  rw [return_eq Λ q,← log_le_iff_le_exp ((actual_law Λ).value_pos q),
    (actual_law Λ).log_value q]
  exact ht

theorem fixed_returns (a : Window Λ h w) (f : Fits p n h w z) (d : Listed p) :
    Bound Λ 33 1.2 ∧ Bound Λ 40 2.18 ∧ Bound Λ 64.5 10.35 := by
  obtain ⟨q₁,he⟩ := (six d).one.bound f d.checked (by norm_num)
  obtain ⟨q₂,hf⟩ := (six d).few.bound f d.checked (by norm_num)
  obtain ⟨q₃,hg⟩ := (six d).mid.bound f d.checked (by norm_num)
  exact ⟨bound q₁ (by linarith only [he,half_cost a f d q₁ one_tail (constants d).1]),
    bound q₂ (by linarith only [hf,half_cost a f d q₂ few_tail (constants d).2]),
    bound q₃ (by linarith only [hg,global_cost a f d q₃])⟩

theorem scaled_return {a Q L R δ k : ℝ} (v : Window Λ h w) (f : Fits p n h w z)
    (d : Listed p) (e : scaled p Q L R δ k) (hq : 0 < Q) (b : Slice n a L R δ) :
    Bound Λ (√(Q*a)) (k*a+0.8) := by
  obtain ⟨q,he⟩ := e.bound f d.checked hq b
  exact bound q ((global_cost v f d q).trans (add_le_add he le_rfl))

end OrdinaryLieb.Tilt
