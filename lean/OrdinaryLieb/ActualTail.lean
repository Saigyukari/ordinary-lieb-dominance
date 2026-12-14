module
public import OrdinaryLieb.Poisson
public import OrdinaryLieb.Samples1
public import OrdinaryLieb.Samples2

/-! Poisson comparison for the actual (rather than trial) return series. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Tilt
open Envelope Envelope.Profile Young Exchange Real LogBound
variable {p : Profile} {n h w i : ℕ} {Λ : n.Partition} {z s r u l x : ℝ}

theorem six (d : Listed p) : Samples p := by
  cases d
  · exact samples1
  · exact samples2
  · exact samples3
  · exact samples4
  · exact samples5
  · exact samples6
  · exact samples7
  · exact samples8
  · exact samples9
  · exact samples10

theorem H_bound (a : Window Λ h w) (f : Fits p n h w z) (hi : i < n) :
    H Λ i ≤ p.cap*(h:ℝ)^2 := by
  have he : H Λ i ≤ ((h:ℝ)+w)^2/4 := by
    rcases eq_zero_or_pos i with rfl|hp
    · have hn := a.size.2
      rw [H,x_zero Λ hi,Nat.cast_zero,sub_zero,add_zero,mul_one]
      linarith only [show (n:ℝ) ≤ (h:ℝ)*w by exact_mod_cast hn,sq_nonneg ((h:ℝ)-w)]
    exact H_ceiling a hi hp
  have hh : (h:ℝ)+w ≤ 2*h+(h:ℝ)*p.t := by linarith [f.width]
  unfold cap
  linarith only [he,pow_le_pow_left₀ (by positivity) hh 2]

theorem H_drift (a : Window Λ h w) (f : Fits p n h w z) (d : Checked p)
    (q : Sample n s) (hr : 0 ≤ r)
    (e : s*p.cap ≤ r*(minSize p-s)*(1+p.z₀)) (hi : i < n) :
    rad n s * (H Λ i/n) ≤ r*n := by
  have hn := q.size
  have hl := sub_pos.mpr q.lt
  have ht : minSize p ≤ n := min_bound f d
  have hd := d.valid.z₀
  have hg : (1+p.z₀)*(h:ℝ)^2 ≤ n :=
    (mul_le_mul_of_nonneg_right (add_le_add_right f.start 1) (sq_nonneg _)).trans_eq f.size.symm
  have he := e.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub ht le_rfl) hr) (show 0 ≤ 1+p.z₀ by linarith))
  have hh : s*H Λ i ≤ r*((n:ℝ)-s)*n := by
    refine le_trans (mul_le_mul_of_nonneg_left (H_bound a f hi) q.nonneg) ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans
      (by rw [mul_assoc (r*_)]; exact mul_le_mul_of_nonneg_left hg (mul_nonneg hr hl.le))
  rw [rad,show 1-s/n = ((n:ℝ)-s)/n by rw [sub_div,div_self hn.ne']]
  field_simp
  linarith only [hh]

theorem actual_prob (Λ : n.Partition) (s : ℝ) (hi : i < n) :
    prob n (actual Λ) s (i+1) * ((i:ℝ)+1) =
    rad n s * (H Λ i/n) * prob n (actual Λ) s i := by
  rw [prob,prob,term,term,actual_step Λ hi,pow_succ,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_succ]
  simp only [div_eq_mul_inv,mul_inv]
  have he := inv_mul_cancel₀ (by positivity : (i:ℝ)+1 ≠ 0)
  linear_combination (actual Λ i*(H Λ i*(n:ℝ)⁻¹)*rad n s ^ i*rad n s*
    (i.factorial:ℝ)⁻¹*(Z n (actual Λ) s)⁻¹)*he

theorem poisson (a : Window Λ h w) (f : Fits p n h w z) (d : Checked p)
    (q : Sample n s) (hr : 0 ≤ r)
    (e : s*p.cap ≤ r*(minSize p-s)*(1+p.z₀)) :
    Tail n (prob n (actual Λ) s) (r*n) := by
  refine ⟨fun _ => (actual_law Λ).prob_nonneg q,(actual_law Λ).total q,
    mul_nonneg hr q.size.le,?_⟩
  intro i hi
  rw [actual_prob Λ s hi]
  exact mul_le_mul_of_nonneg_right (H_drift a f d q hr e hi)
    ((actual_law Λ).prob_nonneg q hi.le)

def Chernoff (r u x l : ℝ) : Prop :=
  0 ≤ r ∧ 1 ≤ u ∧ 0 ≤ x ∧ 0 < l ∧
    16*x ≤ 169*(low u/2-r*(u-1)) ∧ 1+l ≤ l*(1+x)^16

theorem Chernoff.fraction (e : Chernoff r u x l) (hn : 169 ≤ (n:ℝ)) :
    exp (r*n*(u-1)-(n:ℝ)/2*log u) ≤ 1-exp (-l) := by
  obtain ⟨_,hu,hx,hl,he,hp⟩ := e
  have ht : 16*x ≤ (n:ℝ)*(log u/2-r*(u-1)) := by
    have hh : 0 ≤ low u/2-r*(u-1) := by linarith
    exact he.trans (mul_le_mul hn (by linarith [low_log (zero_lt_one.trans_le hu)]) hh
      (Nat.cast_nonneg _))
  have hm : (1+x)^16 ≤ exp ((n:ℝ)/2*log u-r*n*(u-1)) := by
    have h₀ : 1+x ≤ exp x := by linarith [add_one_le_exp x]
    refine (pow_le_pow_left₀ (by linarith) h₀ 16).trans ?_
    rw [← exp_natCast_mul,exp_le_exp]
    push_cast
    linarith only [ht]
  have h₁ : 1+l ≤ exp l := by linarith [add_one_le_exp l]
  rw [← neg_sub,exp_neg,exp_neg]
  refine (inv_anti₀ (by positivity : 0 < (1+x)^16) hm).trans ?_
  refine le_trans (b := 1-(1+l)⁻¹) ?_ (sub_le_sub le_rfl (inv_anti₀ (by positivity) h₁))
  field_simp
  linarith only [hp]

end OrdinaryLieb.Tilt
