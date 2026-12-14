module
public import OrdinaryLieb.SlotPolarization

/-! Symmetric tensors, product states, and induction by pure powers. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} {m k n : ℕ}

def Boson (f : Ket n D) := ∀ (g : SG n) w, f (w ∘ g) = f w
def sym (f : Ket n D) : Ket n D := fun i => (n.factorial:ℂ)⁻¹ * ∑ g : SG n, f (i ∘ g)
def built (v : Fin n → D → ℂ) := sym (productKet v)

theorem Boson.power (u : D → ℂ) (n : ℕ) : Boson (Slots.power u n) :=
  fun g w => Equiv.prod_comp g (fun i => u (w i))

theorem Boson.sym (f : Ket n D) : Boson (Slots.sym f) := by
  intro g w
  unfold Slots.sym
  exact congrArg ((n.factorial:ℂ)⁻¹ * ·) (Equiv.sum_comp (Equiv.mulLeft g) (fun v => f (w ∘ v)))

theorem Boson.fixed {f : Ket n D} (hf : Boson f) : Slots.sym f = f := by
  funext w
  simp only [Slots.sym,hf _ _,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,
    inv_mul_cancel_left₀ (by positivity : (n.factorial:ℂ) ≠ 0)]

theorem sym_span (v : Fin n → D → ℂ) :
    built v ∈ Submodule.span ℂ (Set.range (fun u : D → ℂ => power u n)) := by
  have he : built v = (n.factorial:ℂ)⁻¹ •
      ∑ s ∈ (univ : Finset (Fin n)).powerset, (-1:ℂ)^s.card • power (off v s) n := by
    funext w
    simp only [built,sym,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,polarization]
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun _ _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _)))

variable [Fintype D] [DecidableEq D]
def delta (w : Words n D) : Fin n → D → ℂ := fun i a => if a = w i then 1 else 0

omit [Fintype D] in
theorem product_delta (w z : Words n D) : productKet (delta w) z = if z=w then 1 else 0 := by
  simp only [productKet,delta,Fintype.prod_ite_zero,prod_const_one,funext_iff]

theorem boson_expansion (f : Ket n D) : sym f = ∑ w, f w • built (delta w) := by
  funext i
  simp only [sym,built,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,product_delta,mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun g _ => by simp [mul_ite,mul_comm]

theorem Boson.span {f : Ket n D} (hf : Boson f) :
    f ∈ Submodule.span ℂ (Set.range (fun u : D → ℂ => Slots.power u n)) := by
  rw [← hf.fixed,boson_expansion]
  exact Submodule.sum_mem _ (fun w _ => Submodule.smul_mem _ _ (sym_span _))

theorem Boson.induct {f : Ket n D} (hf : Boson f) {Q : Ket n D → Prop}
    (pow : ∀ u, Q (Slots.power u n)) (zero : Q 0)
    (add : ∀ x y, Q x → Q y → Q (x+y)) (scale : ∀ (c : ℂ) x, Q x → Q (c • x)) : Q f :=
  Submodule.span_induction (p:=fun x _ => Q x) (fun _ h => by obtain ⟨u,rfl⟩ := h;exact pow u)
    zero (fun x y _ _ => add x y) (fun c x _ => scale c x) hf.span

theorem run_sym (y : Ket m D) (f : Ket k D) :
    run (symmOn (unseen (cut m k))) (tens y f) = tens y (sym f) := by
  apply app_ext
  intro i j
  simp only [after_sym,run_smul,run_sum,Finset.sum_apply,Pi.smul_apply,Complex.real_smul,
    Complex.ofReal_inv,Complex.ofReal_natCast,run_U,app_after,tens_app,sym,← mul_sum]
  rw [mul_left_comm]

theorem Boson.run {f : Ket k D} (hf : Boson f) (y : Ket m D) :
    Slots.run (symmOn (unseen (cut m k))) (tens y f) = tens y f := by rw [run_sym,hf.fixed]

end OrdinaryLieb.Slots
