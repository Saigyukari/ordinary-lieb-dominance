module
public import OrdinaryLieb.Many

/-! The reserve coefficient pays for all later coefficients at the
energy cutoff. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Energy
open Real
variable {a b n : ℕ} {x : ℝ}

def idx (n : ℕ) := ⌊(n:ℝ)*reserve⌋₊

theorem reserve_pos : 0 < reserve := by norm_num [reserve]

theorem idx_close (n : ℕ) :
    (idx n:ℝ) ≤ n*reserve ∧ (n:ℝ)*reserve-1 < idx n :=
  ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) reserve_pos.le),
   by unfold idx; linarith only [Nat.lt_floor_add_one ((n:ℝ)*reserve)]⟩

theorem idx_range (hn : 169 ≤ (n:ℝ)) :
    0.125 ≤ (idx n:ℝ)/n ∧ (idx n:ℝ)/n ≤ 0.22 := by
  have hp : 0 < (n:ℝ) := by linarith
  obtain ⟨hl,hr⟩ := idx_close n
  unfold reserve at hl hr
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith

theorem I_eq (hn : 0 < (n:ℝ)) (he : (a:ℝ) = n*x) :
    (n:ℝ)*I x = ent a-a*log (reserve*n)-(a:ℝ)+n*reserve := by
  have hx : 0 ≤ x := nonneg_of_mul_nonneg_right
    (show 0 ≤ (n:ℝ)*x by rw [← he]; positivity) hn
  rw [I,log_mul reserve_pos.ne' hn.ne',he,mul_comm (n:ℝ) x,ent_mul hx hn]
  ring

theorem I_floor (hn : 169 ≤ (n:ℝ)) : (n:ℝ)*I ((idx n:ℝ)/n) ≤ 0.05 := by
  have hp : 0 < (n:ℝ) := by linarith
  have hr := mul_pos reserve_pos hp
  obtain ⟨hl,hu⟩ := idx_close n
  have hm : 20 ≤ reserve*(n:ℝ) := by unfold reserve; linarith
  have hb : 0 < (idx n:ℝ) := by linarith
  have ht := log_tangent hb hr
  rw [← sub_le_iff_le_add',le_div_iff₀ hr] at ht
  rw [I_eq (a := idx n) hp (mul_div_cancel₀ _ hp.ne').symm,ent]
  apply le_of_mul_le_mul_right _ hr
  have hh : ((n:ℝ)*reserve-idx n)^2 ≤ 1 :=
    (pow_le_pow_left₀ (sub_nonneg.mpr hl) (by linarith : (n:ℝ)*reserve-idx n ≤ 1) 2).trans_eq
      (one_pow _)
  linarith only [hh,hm,mul_le_mul_of_nonneg_left ht hb.le]

theorem slot_positive (hn : 0 < n) (a : ℕ) : 0 < slot (cutoff n) a :=
  div_pos (pow_pos (mul_pos rate_pos (cutoff_pos hn)) _) (by positivity)

theorem slot_log (hn : 0 < (n:ℝ)) (a : ℕ) :
    log (slot (cutoff n) a) = a*log (reserve*n)-log (a.factorial:ℝ) := by
  have he : rate*cutoff n = reserve*n := by unfold rate cutoff reserve; ring
  rw [slot,he,log_div (pow_pos (mul_pos reserve_pos hn) a).ne' (by positivity),log_pow]

theorem slot_compare (hn : 0 < (n:ℝ)) (ha : b ≤ a) :
    n*I ((a:ℝ)/n)+log (slot (cutoff n) a) ≤
    n*I ((b:ℝ)/n)+log (slot (cutoff n) b) := by
  have hi := falling_log (show a-b ≤ a by omega)
  rw [Nat.cast_sub ha,sub_sub_cancel] at hi
  have he := Nat.factorial_mul_descFactorial (show a-b ≤ a by omega)
  rw [Nat.sub_sub_self ha] at he
  have hf : log (a.factorial:ℝ) = log (b.factorial:ℝ)+log (a.descFactorial (a-b):ℝ) := by
    rw [← he,Nat.cast_mul,log_mul (by positivity)
      (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))).ne']
  rw [I_eq (a := a) hn (mul_div_cancel₀ _ hn.ne').symm,
    I_eq (a := b) hn (mul_div_cancel₀ _ hn.ne').symm,slot_log hn,slot_log hn]
  linarith only [hi,hf]

theorem order_log (hn : 169 ≤ (n:ℝ)) : log n ≤ 0.04*n-0.05 := by
  have hu : splitLog 169 7 ≤ 5.14 := by
    norm_num [splitLog,LogBound.up,LogBound.P,LogBound.Q]
  have he := (log_split (by norm_num : (0:ℝ) < 169) 7).trans hu
  linarith only [he,hn,log_tangent (by linarith : 0 < (n:ℝ)) (by norm_num : (0:ℝ) < 169)]

theorem pay (hn : 169 ≤ (n:ℝ)) (ha : idx n ≤ a) :
    exp (n*I ((a:ℝ)/n)-0.04*n)*slot (cutoff n) a ≤ slot (cutoff n) (idx n)/n := by
  have hp : 0 < (n:ℝ) := by linarith
  have hs := slot_positive (Nat.cast_pos.mp hp)
  rw [← log_le_log_iff (mul_pos (exp_pos _) (hs a)) (div_pos (hs _) hp),
    log_mul (exp_pos _).ne' (hs _).ne',log_exp,log_div (hs _).ne' hp.ne']
  linarith only [slot_compare hp ha,I_floor hn,order_log hn]

end OrdinaryLieb.Energy
