module
public import OrdinaryLieb.ProbeSpectrum

/-! A collective Cauchy–Schwarz inequality across the probe expansion,
the middle type and the complete old permutation orbit. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} [Fintype D] [DecidableEq D] {m k n : ℕ}

variable {a d l r N : ℕ} {K : ℝ} {f : Ket (d+l) D} {v : Fin r → Ket d D} {u : Fin r → Ket l D}
  {α : a.Partition} {ν : (a+d+l).Partition} {y : Ket (a+d+l) D}

theorem Schmidt.quad (s : Schmidt f v u) (hf : Boson f) (hy : run (P ν) y=y)
    (ha : Horizontal α ν) (hw : width ν ≤ d+l) (hp : ProbeBound D α (d+l) d K)
    (t : ℝ) :
    2*t * (∑ g, energy (pull (assoc a d l) f (orbit y g))) ≤
      t^2 * ((r:ℝ) * (K * (∑ g, energy (pull (assoc a d l) f (orbit y g))) /
        ((a+d).choose d:ℝ))) +
      ∑ g, cutTest (orbit y g) f := by
  let z (g) := pull (assoc a d l) f (orbit y g)
  let h : a ≤ a+d+l := (cut a d).trans (cut (a+d) l)
  have hw' : width ν ≤ a+d+l-a := by omega
  have hn g : run (P α) (z g) = z g := pull_full hf (orbit_type hy g) _ ha hw'
  have hx g : pull (assoc a d l) f (run (strip h α ν) (orbit y g)) = z g :=
    (pull_strip hf (orbit_type hy g) α _ h).trans (hn g)
  have he g : ∑ i, (ip (tens (z g) (v i))
      (contract (u i) (run (strip h α ν) (orbit y g)))).re = energy (z g) := by
    rw [← Complex.re_sum,← s.pair,hx,ip_self,Complex.ofReal_re]
  have hcost i : ∑ g, ∑ μ : (a+d).Partition,
      portion α μ (a+d+l-a) * energy (run (P μ) (tens (z g) (v i))) ≤
      K * (∑ g, energy (z g)) / ((a+d).choose d:ℝ) := by
    rw [mul_sum,sum_div]
    refine sum_le_sum fun g _ => ?_
    rw [show a+d+l-a = d+l by omega]
    change (∑ μ, portion α μ (d+l) * mass (z g) (v i) μ) ≤ _
    rw [portion_sum (hn _) (s.left i)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (hp _ _ (hn _) (s.left i)).trans_eq (by rw [s.unit,mul_one])
  have hh i := (middle_quad (cut a d) ha hw' hy (s.right i) (fun g => tens (z g) (v i)) t).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (hcost i) (sq_nonneg t)) _)
  have hs := sum_le_sum (s:=univ) fun i _ => hh i
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm] at hs
  conv_lhs at hs => rhs;rw [sum_comm]
  conv_rhs at hs => rhs;rw [sum_comm]
  simp only [he,← s.reduced] at hs
  exact hs

theorem quad_finish {Z Y K C : ℝ} (_hc : 0 < C) (hk : 0 < K)
    (h : ∀ t : ℝ, 2*t*Z ≤ t^2 * (K * Z / C) + Y) :
    C*Z ≤ K*Y := by
  have e := h (C/K)
  field_simp at e
  linarith

theorem collective (hf : Boson f) (hy : run (P ν) y=y)
    (ha : Horizontal α ν) (hw : width ν ≤ d+l) (hp : ProbeBound D α (d+l) d K)
    (hk : 0 < K) (hr : (curve f (k:=l)).rank ≤ N) (hc : 0 < N) :
    ((a+d).choose d:ℝ) * (∑ g, energy (pull (assoc a d l) f (orbit y g))) ≤
      (N:ℝ) * K * ∑ g, cutTest (orbit y g) f := by
  obtain ⟨r,hr,v,u,s⟩ := schmidt_exists hf hr
  apply quad_finish (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by positivity)
  intro t
  apply (s.quad hf hy ha hw hp t).trans
  rw [← mul_div_assoc,← mul_assoc (r:ℝ)]
  have hh : (r:ℝ) ≤ N := by exact_mod_cast hr
  have hh' : 0 ≤ ∑ g, energy (pull (assoc a d l) f (orbit y g)) :=
    sum_nonneg fun _ _ => energy_nonneg _
  gcongr

end OrdinaryLieb.Slots
