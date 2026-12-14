module
public import OrdinaryLieb.OrbitTest

/-! The fraction of a smaller probe left in a prescribed middle type
after projection to a full-width strip. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} [Fintype D] [DecidableEq D] {m k n : ℕ}

variable {l : ℕ}
theorem contract_sym {u : Ket k D} (hu : Boson u) (y : Ket (m+k) D) :
    contract u (run (symmOn (unseen (cut m k))) y) = contract u y := by
  apply ip_ext
  intro w
  conv_rhs => rw [ip_contract,← hu.run w,run_move,sym_dag]
  rw [ip_contract]

theorem contract_strip {u : Ket k D} (hu : Boson u) {y : Ket (m+k) D}
    {ν : (m+k).Partition} (hy : run (P ν) y = y) (μ : m.Partition) :
    contract u (run (strip (cut m k) μ ν) y) = run (P μ) (contract u y) := by
  rw [strip,(P_comm _ _).eq,run_mul,hy,filterBlock,run_mul,contract_incl,contract_sym hu]

theorem observe_energy (u : Ket k D) (y : Ket (m+k) D) (x : A (m+k)) :
    (∑ g, energy (contract u (run x (orbit y g)))) =
    (observe u y (x * dag x)).re := by
  rw [← trace_slide,Complex.re_sum]
  simp only [ip_self,Complex.ofReal_re]

theorem filter_energy (u : Ket k D) (y : Ket (m+k) D) {L x : A (m+k)} {w : ℝ}
    (hp : Proj L) (hx : Proj x) (hl : Fixed (cut m k) L)
    (he : L*orbitSum (cut m k) x*L = ((m.factorial:ℝ)*w) • L) :
    (∑ g, energy (contract u (run (L*x) (orbit y g)))) =
      w * ∑ g, energy (contract u (run L (orbit y g))) := by
  rw [observe_energy,observe_energy,dag_mul,hx.self,hp.self,hp.square,
    ← mul_assoc,mul_assoc L,hx.square,observe_weight u y hl he,Complex.real_smul,
    Complex.re_ofReal_mul]

theorem portion_energy {α : l.Partition} {ν : (m+k).Partition} (h : l ≤ m)
    (a : Horizontal α ν) (hw : width ν ≤ m+k-l)
    {y : Ket (m+k) D} (hy : run (P ν) y=y)
    {u : Ket k D} (hu : Boson u) (μ : m.Partition) :
    (∑ g, energy (run (P μ) (contract u (run (strip (h.trans (cut m k)) α ν) (orbit y g))))) =
      portion α μ (m+k-l) * ∑ g, energy (run (P μ) (contract u (orbit y g))) := by
  have hf := filter_energy u y (strip_proj _ μ ν) (strip_proj _ α ν)
    (strip_fixed _ _ _) (strip_average h (cut m k) a hw μ)
  have he (g) : run (P ν) (run (strip (h.trans (cut m k)) α ν) (orbit y g)) =
      run (strip (h.trans (cut m k)) α ν) (orbit y g) := by
    rw [← run_mul,strip,← mul_assoc,P_sq]
  simp only [run_mul,contract_strip hu (orbit_type hy _),contract_strip hu (he _)] at hf
  exact hf

theorem pull_strip {u : Ket k D} (hu : Boson u) {y : Ket n D}
    {ν : n.Partition} (hy : run (P ν) y = y) (μ : m.Partition) (e : n=m+k) (h : m≤n) :
    pull e u (run (strip h μ ν) y) = run (P μ) (pull e u y) := by
  subst n; exact contract_strip hu hy μ

theorem pull_off {u : Ket k D} (hu : Boson u) {y : Ket n D} {ν : n.Partition}
    (hy : run (P ν) y=y) (e : n=m+k) (h : m≤n) (μ : m.Partition) (hn : ¬ Horizontal μ ν) :
    run (P μ) (pull e u y) = 0 := by
  rw [← pull_strip hu hy μ e h,strip_zero h hn,run_zero]
  subst n
  funext i
  exact ip_zero _

theorem pull_full {u : Ket k D} (hu : Boson u) {y : Ket n D} {ν : n.Partition}
    (hy : run (P ν) y=y) (e : n=m+k) {μ : m.Partition} (a : Horizontal μ ν)
    (hw : width ν ≤ n-m) :
    run (P μ) (pull e u y) = pull e u y := by
  have hh : m ≤ n := by omega
  conv_rhs => rw [← run_one (pull e u y),← sum_P m,run_sum]
  symm
  refine sum_eq_single_of_mem μ (mem_univ _) fun δ _ hn => ?_
  exact pull_off hu hy e hh δ (fun b => hn (thin_unique b a hw))

end OrdinaryLieb.Slots
