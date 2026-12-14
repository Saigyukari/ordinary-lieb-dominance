module
public import OrdinaryLieb.ProbeBasis

/-! Regrouping the slots in a short probe. An orthonormal expansion on
the left leaves the entire smaller reduced density on the right. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} [Fintype D] {m k n : ℕ}

variable {a d l r b : ℕ} {f : Ket (d+l) D} {v : Fin r → Ket d D} {u : Fin r → Ket l D}
theorem slice_schmidt (h : Schmidt f v u) (w : Words d D) : slice f w = ∑ i, v i w • u i := by
  funext j
  rw [h.expand,slice]
  simp only [Finset.sum_apply,Pi.smul_apply,tens_app,smul_eq_mul]

theorem isometry (h : Schmidt f v u) (z : Fin r → Ket m D) :
    ∑ w, energy (∑ i, conj (v i w) • z i) = ∑ i, energy (z i) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,← ip_self,ip_sum_left]
  simp only [ip_sum,ip_smul_left,ip_smul,
    starRingEnd_self_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  have e (j) : ∑ w, conj (v j w) * (v i w * ip (z i) (z j)) =
      ip (v j) (v i) * ip (z i) (z j) := by
    rw [ip_eq (v j),sum_mul]
    exact sum_congr rfl fun w _ => by ring
  rw [sum_congr rfl (fun j _ => e j)]
  simp only [h.ortho,ite_mul,zero_mul,one_mul,sum_ite_eq',mem_univ,ite_true]

theorem Schmidt.reduced (h : Schmidt f v u) (y : Ket (m+l) D) :
    cutTest y f = ∑ i, energy (contract (u i) y) := by
  simp only [cutTest,slice_schmidt h,contract_sum,contract_smul]
  exact isometry h _

def pull (e : n=m+k) (f : Ket k D) (y : Ket n D) := contract f (resize e y)

theorem ip_tens_assoc (z : Ket a D) (v : Ket d D) (u : Ket l D) (y : Ket (a+d+l) D) :
    ip (tens z (tens v u)) (resize (assoc a d l) y) = ip (tens (tens z v) u) y := by
  simp only [ip_eq,sum_split_words (m:=a) (k:=d+l),sum_split_words (m:=a+d) (k:=l),
    sum_split_words (m:=d) (k:=l),sum_split_words (m:=a) (k:=d),tens_app,resize,
    Fin.append_assoc,mul_assoc]

theorem Schmidt.pair (h : Schmidt f v u) (z : Ket a D) (y : Ket (a+d+l) D) :
    ip z (pull (assoc a d l) f y) =
      ∑ i, ip (tens z (v i)) (contract (u i) y) := by
  rw [pull,ip_contract,h.expand,tens_total,ip_sum_left]
  exact sum_congr rfl fun i _ => by rw [ip_contract,ip_tens_assoc]

theorem test_reduction (y : Ket (m+l) D) (g : Ket (b+(d+l)) D) :
    cutTest y (resize (assoc b d l).symm g) =
      ∑ w : Words b D, cutTest y (slice g w) := by
  unfold cutTest
  rw [sum_split_words (m:=b) (k:=d)]
  simp only [slice_twice g]

end OrdinaryLieb.Slots
