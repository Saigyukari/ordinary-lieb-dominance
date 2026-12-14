module
public import OrdinaryLieb.MultiplicityOne
public import OrdinaryLieb.Relabel

/-! Symmetric projections on arbitrary sets of slots. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
open scoped Classical
variable {n : ℕ} {s t : Finset (Fin n)} {g k : SG n} {x : A n}

def Inside (s : Finset (Fin n)) (g : SG n) := ∀ i ∉ s, g i = i

theorem Inside.one (s : Finset (Fin n)) : Inside s 1 := by intro i _;rfl
theorem Inside.mul (hg : Inside s g) (hk : Inside s k) : Inside s (g*k) :=
  fun i hi => by rw [Perm.mul_apply,hk i hi,hg i hi]
theorem Inside.inv (hg : Inside s g) : Inside s g⁻¹ :=
  fun i hi => by rw [Perm.inv_eq_iff_eq,hg i hi]
theorem Inside.mono (hg : Inside s g) (hs : s ⊆ t) : Inside t g :=
  fun i hi => hg i (fun h => hi (hs h))
theorem Inside.stay (hg : Inside s g) {i : Fin n} (hi : i ∈ s) : g i ∈ s := by
  by_contra h
  have := g.injective (hg _ h)
  rw [this] at h
  contradiction
theorem Inside.swap {i j : Fin n} (hi : i ∈ s) (hj : j ∈ s) : Inside s (Equiv.swap i j) :=
  fun _ h => swap_apply_of_ne_of_ne (by rintro rfl;contradiction) (by rintro rfl;contradiction)

theorem Inside.comm (hg : Inside s g) (hk : Inside t k) (hd : Disjoint s t) :
    Commute (U g) (U k) := by
  change U g*U k = U k*U g
  rw [← map_mul,← map_mul]
  congr 1
  apply Equiv.ext
  intro i
  rw [Perm.mul_apply,Perm.mul_apply]
  by_cases hi : i ∈ s
  · rw [hk i (disjoint_left.mp hd hi), hk _ (disjoint_left.mp hd (hg.stay hi))]
  rw [hg i hi,hg (k i) (by
    intro h
    have he := hk i (disjoint_left.mp hd h ∘ (fun h' => hk.stay h'))
    rw [he] at h
    contradiction)]

def groupOn (s : Finset (Fin n)) := (univ : Finset (SG n)).filter (Inside s)
def symmOn (s : Finset (Fin n)) : A n :=
  ((groupOn s).card:ℝ)⁻¹ • ∑ g ∈ groupOn s, U g

@[simp] theorem mem_groupOn : g ∈ groupOn s ↔ Inside s g := by simp [groupOn]
theorem groupOn_pos (s : Finset (Fin n)) : 0 < ((groupOn s).card:ℝ) := by
  exact_mod_cast card_pos.mpr ⟨1,mem_groupOn.mpr (Inside.one s)⟩

theorem sym_left (hg : Inside s g) : U g*symmOn s = symmOn s := by
  rw [symmOn,mul_smul_comm,mul_sum]
  congr 1
  refine sum_bij (fun k _ => g*k) ?_ (fun _ _ _ _ => mul_left_cancel) ?_ ?_
  · exact fun k hk => mem_groupOn.mpr (hg.mul (mem_groupOn.mp hk))
  · exact fun k hk => ⟨g⁻¹*k,mem_groupOn.mpr (hg.inv.mul (mem_groupOn.mp hk)),mul_inv_cancel_left _ _⟩
  exact fun _ _ => (map_mul U _ _).symm

@[simp] theorem sym_dag (s : Finset (Fin n)) : dag (symmOn s) = symmOn s := by
  simp only [symmOn,map_smul,map_sum,dag_U]
  congr 1
  refine sum_bij (fun k _ => k⁻¹) ?_ (fun _ _ _ _ hh => inv_injective hh) ?_ (fun _ _ => rfl)
  · exact fun k hk => mem_groupOn.mpr (mem_groupOn.mp hk).inv
  · exact fun k hk => ⟨k⁻¹,mem_groupOn.mpr (mem_groupOn.mp hk).inv,inv_inv _⟩

theorem sym_right (hg : Inside s g) : symmOn s*U g = symmOn s := by
  simpa only [dag_mul,dag_U,inv_inv,sym_dag] using congrArg dag (sym_left hg.inv)

theorem sym_fix_left (h : ∀ g, Inside s g → U g*x=x) : symmOn s*x=x := by
  rw [symmOn,smul_mul_assoc,sum_mul,sum_congr rfl (fun g hg => h g (mem_groupOn.mp hg)),
    sum_const]
  rw [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (groupOn_pos s).ne']

theorem sym_fix_right (h : ∀ g, Inside s g → x*U g=x) : x*symmOn s=x := by
  rw [symmOn,mul_smul_comm,mul_sum,sum_congr rfl (fun g hg => h g (mem_groupOn.mp hg)),
    sum_const]
  rw [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (groupOn_pos s).ne']

theorem sym_proj (s : Finset (Fin n)) : Proj (symmOn s) :=
  ⟨sym_dag s,sym_fix_left fun _ hg => sym_left hg⟩

theorem sym_subset (h : s ⊆ t) : symmOn s*symmOn t = symmOn t :=
  sym_fix_left fun _ hg => sym_left (hg.mono h)

theorem sym_subset' (h : s ⊆ t) : symmOn t*symmOn s = symmOn t :=
  sym_fix_right fun _ hg => sym_right (hg.mono h)

theorem sym_comm (h : ∀ g, Inside s g → Commute x (U g)) : Commute x (symmOn s) := by
  unfold symmOn
  apply Commute.smul_right
  exact Commute.sum_right _ _ _ fun g hg => h g (mem_groupOn.mp hg)

end OrdinaryLieb.Exchange
