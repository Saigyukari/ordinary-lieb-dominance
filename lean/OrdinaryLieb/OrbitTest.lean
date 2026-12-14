module
public import OrdinaryLieb.ShortProbe

/-! Matrix elements averaged over an orbit. This gives the trace rule
needed to compress a full-width strip on both sides of a partial contraction. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} [Fintype D] [DecidableEq D] {m k n : ℕ}

def orbit (y : Ket n D) (g : SG n) := run (U g) y

theorem orbit_mul (y : Ket n D) (g h : SG n) : orbit y (g*h) = run (U g) (orbit y h) := by
  simp only [orbit,map_mul,run_mul]
theorem orbit_type {ν : n.Partition} {y : Ket n D} (hy : run (P ν) y=y) (g : SG n) :
    run (P ν) (orbit y g) = orbit y g := by
  rw [orbit,← run_mul,(P_comm _ _).eq,run_mul,hy]

def observe (u : Ket k D) (y : Ket (m+k) D) : A (m+k) →ₗ[ℝ] ℂ where
  toFun x := ∑ g, ip (contract u (orbit y g)) (contract u (run x (orbit y g)))
  map_add' x z := by
    have hc (w v : Ket (m+k) D) : contract u (w+v) = contract u w + contract u v :=
      funext fun _ => ip_add u _ _
    simp only [run_add,hc,ip_add,sum_add_distrib]
  map_smul' r x := by
    have hc (w : Ket (m+k) D) : contract u (r • w) = r • contract u w :=
      funext fun _ => (ip_smulR u _ r).trans Complex.real_smul.symm
    simp only [RingHom.id_apply,run_smul,hc,ip_smulR,Complex.real_smul,mul_sum]

theorem trace_slide (u : Ket k D) (y : Ket (m+k) D) (x z : A (m+k)) :
    ∑ g, ip (contract u (run x (orbit y g))) (contract u (run z (orbit y g))) =
      observe u y (z * dag x) := by
  induction x using MonoidAlgebra.induction_on with
  | of a =>
    rw [show MonoidAlgebra.of ℝ _ a=U a from rfl,dag_U]
    refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun g => ?_
    have he : run (U a⁻¹) (orbit y (a*g)) = orbit y g := by
      rw [← orbit_mul,inv_mul_cancel_left]
    change _ = ip (contract u (orbit y (a*g))) (contract u (run _ (orbit y (a*g))))
    rw [run_mul z,he,orbit_mul]
  | add x z' hx hz =>
    have hc (w v : Ket (m+k) D) : contract u (w+v) = contract u w + contract u v :=
      funext fun _ => ip_add u _ _
    simp only [run_add,hc,ip_add_left,sum_add_distrib,map_add,mul_add,hx,hz]
  | smul r x hx =>
    have hc (w : Ket (m+k) D) : contract u (r • w) = (r:ℂ) • contract u w :=
      funext fun _ => ip_smulR u _ r
    simp only [run_smul,hc,ip_smul_left,Complex.conj_ofReal,← mul_sum,hx,
      map_smul,mul_smul_comm,Complex.real_smul]

theorem observe_conj (u : Ket k D) (y : Ket (m+k) D) (x : A (m+k)) (g : SG m) :
    observe u y (incl (cut m k) (U g) * x * incl (cut m k) (U g⁻¹)) = observe u y x := by
  rw [← dag_U,← dag_incl,← trace_slide]
  change _ = ∑ h, ip (contract u (orbit y h)) (contract u (run x (orbit y h)))
  refine sum_congr rfl fun h _ => ?_
  rw [run_mul,contract_incl,contract_incl,run_move,dag_U,← run_mul,← map_mul,inv_mul_cancel,
    map_one,run_one]

theorem observe_weight (u : Ket k D) (y : Ket (m+k) D) {L x : A (m+k)}
    (hl : Fixed (cut m k) L) {w : ℝ}
    (he : L*orbitSum (cut m k) x*L = ((m.factorial:ℝ)*w) • L) :
    observe u y (L*x*L) = w • observe u y L := by
  apply smul_right_injective ℂ (by positivity : (m.factorial:ℝ) ≠ 0)
  change (m.factorial:ℝ) • _ = (m.factorial:ℝ) • _
  rw [← mul_smul,← map_smul (observe u y) _ L,← he,orbitSum,
    mul_sum,sum_mul,map_sum]
  have h (g : SG m) : L * (incl (cut m k) (U g)*x*incl (cut m k) (U g⁻¹))*L =
      incl (cut m k) (U g)*(L*x*L)*incl (cut m k) (U g⁻¹) := by
    rw [← mul_assoc,← mul_assoc,(hl _).eq,mul_assoc _ (incl _ _),← (hl (U g⁻¹)).eq]
    simp only [mul_assoc]
  simp only [h,observe_conj,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
    Nat.cast_smul_eq_nsmul]

end OrdinaryLieb.Slots
