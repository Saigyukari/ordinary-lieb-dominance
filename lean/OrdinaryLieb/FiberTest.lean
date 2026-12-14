module
public import OrdinaryLieb.ActiveKernel

/-! Split the full matrix coefficient into active patterns and move each to the initial interval. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D E : Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E] {m k n b : ℕ}


open Sum
theorem number_perm (u v : D → ℂ) (g : SG n) (y : Ket n D) :
    number u v n *ᵥ run (U g) y = run (U g) (number u v n *ᵥ y) := by
  rw [number,sum_mulVec,sum_mulVec,run_total,← Equiv.sum_comp g (fun i =>
    op u v i *ᵥ run (U g) y)]
  exact sum_congr rfl fun i _ => op_perm u v g i y

theorem kernel_perm (u v : D → ℂ) (g : SG n) (y : Ket n D) (t : ℝ) (b : ℕ) :
    kernel u v n t b *ᵥ run (U g) y = run (U g) (kernel u v n t b *ᵥ y) := by
  induction b generalizing y with
  | zero => rw [kernel,one_mulVec,one_mulVec]
  | succ r ih =>
    rw [kernel,← mulVec_mulVec,← mulVec_mulVec,step,sub_mulVec,sub_mulVec,smul_mulVec,smul_mulVec,
      one_mulVec,one_mulVec,number_perm,← run_scale,← show ∀ a d : Ket n D, run (U g) (a-d) = run (U g) a - run (U g) d from fun a d => mulVec_sub ..,ih]

def field (u v : D → ℂ) (t : ℝ) (b : ℕ) (S : Finset (Fin n)) (y : Ket n (D ⊕ E)) :=
  ∑ i with active i = S, conj (y i) * (kernel (padLeft E u) (padLeft E v) n t b *ᵥ y) i

theorem field_move (u v : D → ℂ) (t : ℝ) (b : ℕ) (S : Finset (Fin n)) (y : Ket n (D ⊕ E))
    (g : SG n) : field u v t b (S.image g) (orbit y g) = field u v t b S y := by
  have h (w : Words n (D ⊕ E)) : active (w ∘ g) = S ↔ active w = S.image g := by
    have ht : (active (w ∘ g)).image g = active w := by
      ext i
      rw [mem_image,mem_active]
      refine ⟨?_,fun hi => ⟨g⁻¹ i,by simp [mem_active,hi],by simp⟩⟩
      rintro ⟨j,hj,rfl⟩;exact (mem_active (w ∘ g) j).mp hj
    rw [← ht,image_inj g.injective]
  simp only [field,orbit,kernel_perm,run_U]
  refine sum_bij (fun w _ => w ∘ g) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro w hw
    exact mem_filter.mpr ⟨mem_univ _,(h _).mpr (mem_filter.mp hw).2⟩
  · intro i _ j _ he;exact g.surjective.injective_comp_right he
  intro w hw
  have he : (w ∘ ⇑g⁻¹) ∘ g = w := by funext i;simp
  exact ⟨_,mem_filter.mpr ⟨mem_univ _, (h _).mp (he.symm ▸ (mem_filter.mp hw).2)⟩,he⟩

theorem field_front (u v : D → ℂ) (t : ℝ) (b : ℕ) (y : Ket (m+k) (D ⊕ E)) :
    field u v t b (front m k) y =
      ∑ w : Words k E, ip (packed y w) (kernel u v m t b *ᵥ packed y w) := by
  rw [field,sum_front]
  refine sum_congr rfl fun w _ => ?_
  rw [← packed_kernel]; rfl


def partTest (V : Fin b → D → ℂ) (y : Ket n (D ⊕ E)) (S : Finset (Fin n)) (t : ℝ) :=
  (probe V fun u v => field u v t b S y).re / falling t b

theorem partTest_move (V : Fin b → D → ℂ) (y : Ket n (D ⊕ E)) (S : Finset (Fin n))
    (t : ℝ) (g : SG n) :
    partTest V (orbit y g) (S.image g) t = partTest V y S t := by simp only [partTest,field_move]

theorem partTest_front (V : Fin b → D → ℂ) (y : Ket (m+k) (D ⊕ E)) (t : ℝ) :
    partTest V y (front m k) t = ∑ w : Words k E, normTest (packed y w) (built V) t := by
  simp only [partTest,field_front,probe_sum,Complex.re_sum,sum_div,normTest,expected,built_ip,kernel_ip]

omit [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E] in
theorem off_left (V : Fin b → D → ℂ) (s : Finset (Fin b)) :
    off (padLeft E ∘ V) s = padLeft E (off V s) := by
  funext a
  cases a <;> simp [off,padLeft]

theorem partTest_sum (V : Fin b → D → ℂ) (y : Ket n (D ⊕ E)) (t : ℝ) :
    ∑ S, partTest V y S t = normTest y (built (padLeft E ∘ V)) t := by
  simp only [partTest,← sum_div,← Complex.re_sum,← probe_sum,normTest,expected,built_ip,kernel_ip]
  simp only [field,sum_fiberwise,probe,off_left,ip_eq]

end OrdinaryLieb.Slots
