module
public import OrdinaryLieb.Portion

/-! A quadratic estimate summed on a permutation orbit. The projection
weight is moved to the other factor without division by a zero weight. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} [Fintype D] [DecidableEq D] {m k n : ℕ}

variable {I G : Type} [Fintype I] [Fintype G]
theorem ip_quad (z y : I → ℂ) (t : ℝ) :
    (2*t) * (ip z y).re ≤ t^2 * energy z + energy y := by
  have h := energy_nonneg ((t:ℂ) • z + (-1:ℂ) • y)
  rw [← Complex.ofReal_re (energy _),← ip_self,ip_add_left,ip_add,ip_add,
    ip_smul_left,ip_smul_left,ip_smul_left,ip_smul_left,ip_smul,ip_smul,ip_smul,ip_smul,
    ip_self,ip_self,← ip_conj z y] at h
  simp only [Complex.conj_ofReal,map_neg,map_one,Complex.add_re,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,
    Complex.neg_re,Complex.neg_im,Complex.one_re,Complex.one_im] at h
  linarith

theorem orbit_quad (z y : G → I → ℂ) {w x : ℝ} (hw : 0≤w) (hx : 0≤x)
    (e : ∑ g, energy (y g) = w*x) (t : ℝ) :
    (2*t) * (∑ g, (ip (z g) (y g)).re) ≤ t^2 * (w * ∑ g, energy (z g)) + x := by
  rcases hw.eq_or_lt with he|hw
  · subst w
    rw [zero_mul] at e
    have hy (g) : y g = 0 :=
      ip_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun i _ => energy_nonneg _).mp e g (mem_univ _))
    simpa only [hy,ip_zero,Complex.zero_re,sum_const_zero,mul_zero,zero_mul,zero_add] using hx
  have h := sum_le_sum (s:=univ) (fun g _ => ip_quad (z g) (y g) (t*w))
  rw [sum_add_distrib,← mul_sum,← mul_sum,e] at h
  apply le_of_mul_le_mul_left _ hw
  linarith

theorem ip_proj_sum (x y : Ket n D) :
    ∑ μ : n.Partition, ip (run (P μ) x) (run (P μ) y) = ip x y := by
  simp only [run_move,dag_P,← run_mul,P_sq,← ip_sum,← run_sum,sum_P,run_one]

theorem energy_sum (x : Ket n D) : ∑ μ : n.Partition, energy (run (P μ) x) = energy x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [← ip_self,ip_proj_sum]

theorem portion_nonneg (α : n.Partition) (μ : m.Partition) {q : ℕ} (hw : width α ≤ q)
    (he : m-n ≤ q) : 0 ≤ portion α μ q := by
  rw [portion]
  split
  · by_cases hu : width μ ≤ q
    · exact div_nonneg (norm_positive hu he).le (by positivity)
    rw [wide_zero hw (lt_of_not_ge hu),zero_div]
  exact le_rfl

theorem middle_quad {α : n.Partition} {ν : (m+k).Partition} (h : n ≤ m)
    (a : Horizontal α ν) (hw : width ν ≤ m+k-n)
    {y : Ket (m+k) D} (hy : run (P ν) y=y)
    {u : Ket k D} (hu : Boson u) (z : SG (m+k) → Ket m D) (t : ℝ) :
    (2*t) * ∑ g, (ip (z g)
      (contract u (run (strip (h.trans (cut m k)) α ν) (orbit y g)))).re ≤
      t^2 * (∑ g, ∑ μ : m.Partition, portion α μ (m+k-n) * energy (run (P μ) (z g))) +
      ∑ g, energy (contract u (orbit y g)) := by
  have hw' : width α ≤ m+k-n := (YoungDiagram.le_iff_forall_rowLen_le.mp a.sub 0).trans hw
  let F (g) := contract u (run (strip (h.trans (cut m k)) α ν) (orbit y g))
  have hh (μ : m.Partition) := orbit_quad (fun g => run (P μ) (z g)) (fun g => run (P μ) (F g))
    (portion_nonneg α μ hw' (by omega)) (sum_nonneg (fun g _ => energy_nonneg _))
    (portion_energy h a hw hy hu μ) t
  have hs := sum_le_sum (s:=univ) (fun μ _ => hh μ)
  simp only [sum_add_distrib,← mul_sum] at hs
  conv_lhs at hs => rhs;rw [sum_comm]
  conv_rhs at hs => lhs;rhs; arg 2; ext μ;rw [mul_sum]
  conv_rhs at hs => lhs;rhs;rw [sum_comm]
  conv_rhs at hs => rhs;rw [sum_comm]
  simp only [← Complex.re_sum,ip_proj_sum,energy_sum] at hs
  rw [← Complex.re_sum]
  exact hs

end OrdinaryLieb.Slots
