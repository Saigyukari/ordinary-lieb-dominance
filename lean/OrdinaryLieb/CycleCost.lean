module
public import OrdinaryLieb.MatchingCost

/-! The second Cauchy factor, with a free scale d for excluding sites.
This applies to either color scheme. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Energy
open Finset Real
variable {n a : ℕ} {μ : Multiset ℕ} {u v d s x B U : ℝ}

def radius (s d : ℝ) := (26/5)^2/(s*d)
def multiplier (s v : ℝ) := rate^2*v*s^2

theorem mode_length (h : μ ∈ counts (Fin n) a) :
    μ.card = a ∧ μ.sum = 2*a+extra μ ∧ extra μ ≤ n-2*a := by
  obtain ⟨hm,hc⟩ := mem_filter.mp h
  obtain ⟨h₁,h₂,_⟩ := sizes hm
  unfold extra
  omega

theorem mode_cost (h : μ ∈ counts (Fin n) a) (hn : 0 < (n:ℝ)) (hs : 0 < s)
    (hv : 0 < v) (hd : 0 < d) :
    normalizedFactor n μ ^ 2 / modeWeight n (s/n) v μ =
      ((a.factorial:ℝ)^2 / multiplier s v ^ a)*matchCost n a *
        adjust (n-2*a) (extra μ) (d*n) * charge (radius s d) μ := by
  obtain ⟨hc,he,hl⟩ := mode_length h
  have h₁ : 2*a ≤ μ.sum := by omega
  have hf := Nat.descFactorial_mul_descFactorial (n := n) h₁
  rw [show μ.sum-2*a = extra μ by omega] at hf
  have hz : 0 < (zFactor μ:ℝ) := Nat.cast_pos.mpr (zFactor_pos (mem_filter.mp h).1)
  have hm : 0 < ((n-2*a).descFactorial (extra μ):ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hl)
  have ht : 0 < (n.descFactorial (2*a):ℝ) := Nat.cast_pos.mpr
    (Nat.descFactorial_pos.mpr (h₁.trans (sizes (mem_filter.mp h).1).2.1))
  have hr := rate_pos
  have hk : μ.sum-2*μ.card = extra μ := rfl
  unfold normalizedFactor cycleFactor modeWeight mass multiplier matchCost adjust charge radius
  dsimp only
  rw [hk,hc,← hf,Nat.cast_mul,he,pow_add,div_pow,div_pow,div_pow]
  simp only [mul_pow,div_pow,← pow_mul]
  field_simp
  ring

theorem series_cost (hn : 0 < (n:ℝ)) (hs : 0 < s) (hv : 0 < v) (hd : 0 < d)
    (hB : 0 ≤ B) (hA : ∀ l, l ≤ n-2*a → adjust (n-2*a) l (d*n) ≤ B)
    (hG : G n (radius s d) ≤ U) :
    ∑ μ ∈ counts (Fin n) a, normalizedFactor n μ ^ 2 / modeWeight n (s/n) v μ ≤
      matchCost n a*B * (a.factorial:ℝ) * (U/(2*multiplier s v))^a := by
  have hx : 0 ≤ radius s d := by unfold radius; positivity
  have hr : 0 < multiplier s v := by unfold multiplier rate; positivity
  let C := ((a.factorial:ℝ)^2 / multiplier s v ^ a) * matchCost n a
  have hc : 0 ≤ C := mul_nonneg (by positivity) (match_nonneg ..)
  have he : ∑ μ ∈ counts (Fin n) a, normalizedFactor n μ ^ 2 / modeWeight n (s/n) v μ ≤
      C*B*∑ μ ∈ counts (Fin n) a, charge (radius s d) μ := by
    rw [mul_sum]
    apply sum_le_sum
    intro μ hμ
    rw [mode_cost hμ hn hs hv hd]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hA _ (mode_length hμ).2.2) hc) (by unfold charge; positivity)
  refine (he.trans (mul_le_mul_of_nonneg_left ((series_upper hx n a).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (G_nonneg n hx) hG _) (by positivity)))
    (mul_nonneg hc hB))).trans_eq ?_
  dsimp [C]
  rw [div_pow,mul_pow]
  field_simp

section Representation
open Equiv
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
variable (ρ : Representation ℂ (Perm (Fin n)) V)

theorem color_pos (hu : 0 < u) (hv : 0 < v) :
    1 ≤ coloredReturns ρ u v := by
  rw [colored_modes]
  have he := single_le_sum (f := fun μ => modeWeight (Fintype.card (Fin n)) u v μ *
    ‖modeScore ρ μ‖^2) (fun μ hμ => mul_nonneg (modeWeight_pos hu hv hμ).le (sq_nonneg _))
    (empty_mem_modes (ι := Fin n))
  simpa [modeWeight] using he

theorem color_bound {J W : ℝ} (ha : 0 < a) (hn : 0 < (n:ℝ)) (hs : 0 < s)
    (hv : 0 < v) (hd : 0 < d) (hB : 0 ≤ B)
    (hA : ∀ l, l ≤ n-2*a → adjust (n-2*a) l (d*n) ≤ B)
    (hG : G n (radius s d) ≤ U) (hj : matchCost n a ≤ J)
    (hw : coloredReturns ρ (s/n) v - 1 ≤ W) :
    D ρ a ^ 2 ≤ W * (J*B * (a.factorial:ℝ) * (U/(2*multiplier s v))^a) := by
  have he := D_square ρ ha (div_pos hs hn) hv
  rw [Fintype.card_fin] at he
  have ht : 0 ≤ U := (G_nonneg n (by unfold radius; positivity)).trans hG
  have hh := sub_nonneg.mpr (color_pos ρ (div_pos hs hn) hv)
  refine (he.trans (mul_le_mul_of_nonneg_left (series_cost hn hs hv hd hB hA hG) hh)).trans
    (mul_le_mul hw ?_ ?_ (hh.trans hw))
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj hB) (Nat.cast_nonneg _))
      (by unfold multiplier rate; positivity)
  · have := match_nonneg n a
    unfold multiplier rate
    positivity

theorem plain_bound {y W : ℝ} (ha : 0 < a) (hn : 0 < (n:ℝ)) (hs : 0 < s)
    (hy : 0 < y) (hl : 2*(a:ℝ) ≤ (1-y)*n) (hG : G n (radius s y) ≤ U)
    (hw : returns ρ (s/n) ≤ W) :
    D ρ a ^ 2 ≤ (W-1) * (1/√y * (a.factorial:ℝ) * (U/(2*rate^2*s^2))^a) := by
  have hn' : 2*a ≤ n := by
    exact_mod_cast (show 2*(a:ℝ) ≤ (n:ℝ) by linarith [mul_pos hy hn])
  have hh : y*n ≤ (↑(n-2*a):ℝ) := by
    rw [Nat.cast_sub hn',Nat.cast_mul,Nat.cast_ofNat]; linarith
  have he := color_bound ρ (s := s) (v := 1) (d := y) (W := W-1)
    ha hn hs one_pos hy zero_le_one
    (fun _ h => adjust_small h (mul_pos hy hn) hh) hG
    (match_fraction hn hy hl) (by rw [colored_one]; linarith)
  simpa only [multiplier,mul_one,mul_assoc] using he

end Representation

end OrdinaryLieb.Energy
