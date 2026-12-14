module
public import OrdinaryLieb.Probes

/-! A product of marked operators on a suffix is a single partial inner
product against a pure power, followed by insertion of another. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} [Fintype D] [DecidableEq D] {m k n : ℕ}

open Function
variable (u v : D → ℂ)

theorem cast_mask (s : Finset (Fin n)) (y : Ket (n+1) D) (i : Words n D) (a : D) :
    (mask u v (s.map Fin.castSuccEmb) *ᵥ y) (push i a) =
    (mask u v s *ᵥ (fun w => y (push w a))) i := by
  induction s using Finset.induction_on generalizing i with
  | empty => simp only [map_empty,mask_empty,one_mulVec]
  | @insert p s hp ih =>
    have hn : Fin.castSuccEmb p ∉ s.map Fin.castSuccEmb :=
      fun h => hp ((mem_map' _).mp h)
    rw [map_insert,mask_insert _ _ hn,mask_insert _ _ hp,← mulVec_mulVec,← mulVec_mulVec,
      op_at,op_at,Fin.coe_castSuccEmb,push_in]
    have he (x : D) : update (push i a) p.castSucc x = push (update i p x) a :=
      (Fin.snoc_update (α:=fun _ => D) a i p x).symm
    simp only [he,ih]

theorem tail_last (m k : ℕ) :
    unseen (cut m (k+1)) =
    insert (Fin.last (m+k)) ((unseen (cut m k)).map Fin.castSuccEmb) := by
  ext i
  induction i using Fin.lastCases with
  | last => simp [mem_unseen]
  | cast i =>
    have hi : i.castSucc ∈ (unseen (cut m k)).map Fin.castSuccEmb ↔ i ∈ unseen (cut m k) :=
      mem_map' _
    simp only [mem_insert,hi,mem_unseen,Fin.ext_iff,Fin.val_last,Fin.val_castSucc];omega

theorem mask_tail (y : Ket (m+k) D) (i : Words m D) (j : Words k D) :
    (mask u v (unseen (cut m k)) *ᵥ y) (Fin.append i j) =
      power v k j * contract (power u k) y i := by
  induction k with
  | zero =>
    have he : unseen (cut m 0) = ∅ := card_eq_zero.mp (by rw [card_unseen];omega)
    rw [he,mask_empty,one_mulVec,contract_eq,Fintype.sum_unique,Subsingleton.elim j default]
    simp [power]
  | succ k ih =>
    have hn : Fin.last (m+k) ∉ (unseen (cut m k)).map Fin.castSuccEmb := by
      simp [mem_map]
    obtain ⟨⟨a,w⟩,rfl⟩ := (Fin.snocEquiv (n:=k) fun _ => D).surjective j
    have hpush (z : Words k D) (b : D) :
        Fin.append (m:=m) (n:=k+1) i (push z b) = push (Fin.append i z) b := Fin.append_snoc _ _ _
    change (mask u v (unseen (cut m (k+1))) *ᵥ y) (Fin.append i (push w a)) =
      power v (k+1) (push w a) * contract (power u (k+1)) y i
    rw [tail_last,mask_insert u v hn,← mulVec_mulVec,hpush,op_at,push_out,power_push,contract_eq,
      sum_push]
    have hu (z : Words (m+k) D) (b : D) : update (push z a) (Fin.last (m+k)) b = push z b := by
      funext r
      induction r using Fin.lastCases with
      | last => simp
      | cast r => simp
    simp only [hu,cast_mask,ih,contract_eq,power_push,hpush,map_mul,mul_sum]
    conv_lhs => rw [sum_comm]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    ring


theorem ip_mask_tail (y : Ket (m+k) D) :
    ip y (mask u v (unseen (cut m k)) *ᵥ y) =
      ip (contract (power v k) y) (contract (power u k) y) := by
  have he : mask u v (unseen (cut m k)) *ᵥ y =
      tens (contract (power u k) y) (power v k) :=
    app_ext fun i j => by rw [mask_tail,tens_app,mul_comm]
  rw [he,← ip_conj,← ip_contract,ip_conj]

omit [DecidableEq D] in
theorem contract_add (u v : Ket k D) (y : Ket (m+k) D) :
    contract (u+v) y = contract u y + contract v y := funext fun _ => ip_add_left _ _ _

omit [DecidableEq D] in
theorem contract_smul (u : Ket k D) (y : Ket (m+k) D) (c : ℂ) :
    contract (c • u) y = conj c • contract u y := funext fun _ => ip_smul_left _ _ _

omit [DecidableEq D] in
theorem contract_sum {ι : Type*} (s : Finset ι) (u : ι → Ket k D) (y : Ket (m+k) D) :
    contract (∑ i ∈ s, u i) y = ∑ i ∈ s, contract (u i) y := by
  funext w;rw [Finset.sum_apply];exact ip_sum_left _ _ _

def slice (f : Ket (n+k) D) (i : Words n D) : Ket k D := fun w => f (Fin.append i w)

omit [Fintype D] [DecidableEq D] in
theorem slice_power (i : Words n D) :
    slice (power v (n+k)) i = power v n i • power v k := by
  funext j
  rw [← power_tens,slice,tens_app];rfl

omit [Fintype D] [DecidableEq D] in
theorem slice_built (i : Words n D) (V : Fin (n+k) → D → ℂ) :
    slice (built V) i = ∑ s ∈ families (n+k), (pw s*power (off V s) n i) • power (off V s) k := by
  funext j
  rw [built_sum,slice]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← power_tens (m:=n) (k:=k),tens_app,mul_assoc]


def cutTest (y : Ket (m+k) D) (f : Ket (n+k) D) :=
  ∑ i : Words n D, energy (contract (slice f i) y)

theorem hit_tail (y : Ket (m+k) D) (V : Fin (n+k) → D → ℂ) :
    hit y V (unseen (cut m k)) = cutTest y (built V) := by
  have he (i : Words n D) :
      ip (contract (slice (built V) i) y) (contract (slice (built V) i) y) =
      probe V (fun a b => (conj (power a n i)*power b n i) *
        ip (contract (power b k) y) (contract (power a k) y)) := by
    unfold probe
    rw [slice_built,contract_sum,ip_sum_left,sum_comm (f:=fun s t =>
      conj (pw s)*pw t *
        ((conj (power (off V s) n i)*power (off V t) n i) *
          ip (contract (power (off V t) k) y) (contract (power (off V s) k) y)))]
    refine sum_congr rfl fun t _ => ?_
    rw [ip_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [contract_smul,contract_smul,ip_smul_left,ip_smul,starRingEnd_apply,starRingEnd_apply,
      star_star,map_mul]
    ring
  have h (i : Words n D) := (ip_self (contract (slice (built V) i) y)).symm.trans (he i)
  rw [hit,cutTest,← Complex.ofReal_re (∑ i : Words n D, energy (contract (slice (built V) i) y)),
    Complex.ofReal_sum,sum_congr rfl (fun i _ => h i),← probe_sum]
  congr 1
  apply probe_congr
  intro a b
  rw [card_unseen,show n+k-(m+k-m)=n by omega,ip_mask_tail,← sum_mul,← ip_eq,ip_power]

end OrdinaryLieb.Slots
