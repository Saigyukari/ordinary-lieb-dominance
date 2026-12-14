module
public import OrdinaryLieb.Anchor

/-! Testing a reciprocal by two functions, with and without one power of
the radial variable. The same scalar moments serve both tests. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Radial
open Real MeasureTheory Set Filter Topology

def invPower (k : ℕ) (x : ℝ) := 1/(x+1/4)^k

theorem invPower_ok (k : ℕ) : Integrable (invPower k) ν := by
  unfold invPower
  simp_rw [add_comm _ (1/4:ℝ)]
  exact recip_ok (by norm_num) k

theorem invPower_moment (k : ℕ) :
    (∫ x, invPower k x ∂ν) = 4^k - k * ∫ x, invPower (k+1) x ∂ν := by
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt (invPower k)
      (- (k:ℝ) * invPower (k+1) x) x := by
    intro x hx
    unfold invPower
    have hx' : 0 < x+1/4 := by positivity
    convert (hasDerivAt_const x (1:ℝ)).div
      (((hasDerivAt_id' x).add_const (1/4)).fun_pow k) (by positivity) using 1
    simp
    rcases k with _|k
    · simp
    · rw [Nat.add_sub_cancel,pow_succ,pow_succ]
      field_simp
  have hc : ContinuousAt (invPower k) 0 := by
    unfold invPower
    exact continuousAt_const.div ((continuousAt_id.add_const _).pow _) (by
      change ((0:ℝ)+1/4)^k ≠ 0
      positivity)
  have ht : Tendsto (fun x => invPower k x * exp (-x)) atTop (𝓝 0) := by
    have h := tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
    simp only [pow_zero, one_mul] at h
    apply squeeze_zero' _ _ h
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      unfold invPower
      positivity
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      apply mul_le_of_le_one_left (exp_pos _).le
      exact div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by
        have : 0 < x := by linarith
        positivity)
  have h := parts (invPower_ok k) ((invPower_ok (k+1)).const_mul (-(k:ℝ))) hd hc ht
  rw [integral_const_mul] at h
  simpa [invPower, one_div,sub_eq_add_neg] using h

def e := A (1/4)
def f := 4-e
def j := (16-f)/2

theorem inv_one : (∫ x, invPower 1 x ∂ν) = e := by
  unfold invPower e A
  simp [add_comm]

theorem inv_two : (∫ x, invPower 2 x ∂ν) = f := by
  have h := invPower_moment 1
  rw [inv_one] at h
  norm_num at h
  unfold f
  linarith

theorem inv_three : (∫ x, invPower 3 x ∂ν) = j := by
  have h := invPower_moment 2
  rw [inv_two] at h
  norm_num at h
  unfold j
  linarith

structure Mean (u : ℝ → ℝ) (m : ℝ) : Prop where
  ok : Integrable u ν
  eq : (∫ x, u x ∂ν) = m

theorem Mean.pow (k : ℕ) : Mean (fun x => x^k) (k.factorial:ℝ) :=
  ⟨pow_ok k,pow_int k⟩

theorem Mean.add {u v : ℝ → ℝ} {m n : ℝ} (a : Mean u m) (b : Mean v n) :
    Mean (fun x => u x+v x) (m+n) :=
  ⟨a.ok.add b.ok,by rw [integral_add a.ok b.ok,a.eq,b.eq]⟩

theorem Mean.sub {u v : ℝ → ℝ} {m n : ℝ} (a : Mean u m) (b : Mean v n) :
    Mean (fun x => u x-v x) (m-n) :=
  ⟨a.ok.sub b.ok,by rw [integral_sub a.ok b.ok,a.eq,b.eq]⟩

theorem Mean.mul {u : ℝ → ℝ} {m : ℝ} (a : Mean u m) (c : ℝ) :
    Mean (fun x => c*u x) (c*m) :=
  ⟨a.ok.const_mul c,by rw [integral_const_mul,a.eq]⟩

theorem Mean.congr {u v : ℝ → ℝ} {m : ℝ} (a : Mean u m)
    (h : ∀ x, 0 < x → u x = v x) : Mean v m := by
  have he : u =ᵐ[ν] v := pos_ae.mono h
  exact ⟨a.ok.congr he,(integral_congr_ae he).symm.trans a.eq⟩

theorem Mean.le {u v : ℝ → ℝ} {m n : ℝ} (a : Mean u m) (b : Mean v n)
    (h : ∀ x, 0 < x → u x ≤ v x) : m ≤ n := by
  rw [← a.eq,← b.eq]
  exact integral_mono_ae a.ok b.ok (pos_ae.mono h)

theorem mean_one : Mean (fun _ => (1:ℝ)) 1 := by simpa using Mean.pow 0
theorem mean_X : Mean (fun x => x) 1 := by simpa using Mean.pow 1
theorem mean_inv1 : Mean (invPower 1) e := ⟨invPower_ok _,inv_one⟩
theorem mean_inv2 : Mean (invPower 2) f := ⟨invPower_ok _,inv_two⟩
theorem mean_inv3 : Mean (invPower 3) j := ⟨invPower_ok _,inv_three⟩
theorem mean_A {t : ℝ} (ht : 0<t) : Mean (fun x => 1/(t+x)) (A t) := ⟨A_ok ht,rfl⟩

end OrdinaryLieb.Radial
