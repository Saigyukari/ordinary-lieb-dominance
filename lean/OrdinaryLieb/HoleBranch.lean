module
public import OrdinaryLieb.HoleGeometry

/-! Two opposite branching chains at a common slot. On a rectangle
their last contents sum to the total exchange field. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young YoungDiagram
open scoped Classical
variable {m k n b p : ℕ} {μ : m.Partition} {ν : (m+1).Partition}
  {α : k.Partition} {ξ : (k+1).Partition} {Λ : n.Partition}

theorem placed_comp (a : m ≤ k) (h : k ≤ n) (g : SG n) (x : A m) :
    placed h g (incl a x) = placed (a.trans h) g x := by
  rw [placed_eq,placed_eq,incl_comp]

theorem placed_P_self (g : SG n) (Λ : n.Partition) : placed le_rfl g (P Λ)=P Λ := by
  rw [placed_eq,incl_refl,← (P_comm _ _).eq,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

theorem placed_J_pair (h : m+1 ≤ n) (u : k+1 ≤ n) (e : m+(k+1)=n) :
    incl h (J m) + placed u Fin.revPerm (J k) = Z (marked h) := by
  rw [placed_J h u e,Y,add_sub_cancel]

theorem content_pair (h : m+1 ≤ n) (u : k+1 ≤ n) (e : m+(k+1)=n)
    (hr : ofPartition Λ = rect b p)
    (hne : P Λ * incl h (E μ ν) * placed u Fin.revPerm (E α ξ) ≠ 0) :
    c μ ν + c α ξ = (p:ℝ)-b := by
  let x := incl h (E μ ν)
  let y := placed u Fin.revPerm (E α ξ)
  have hv : x * incl h (J m) = c μ ν • x := by
    unfold x;rw [← map_mul,E_J,map_smul]
  have hw : placed u Fin.revPerm (J k) * y = c α ξ • y := by
    unfold y;rw [← map_mul,J_E,map_smul]
  have hh : P Λ*x*(incl h (J m)+placed u Fin.revPerm (J k))*y =
      (c μ ν + c α ξ) • (P Λ*x*y) := by
    rw [mul_add,add_mul,mul_assoc (P Λ) x (incl h _),hv,mul_smul_comm,smul_mul_assoc,
      mul_assoc _ (placed u Fin.revPerm (J k)),hw,mul_smul_comm,add_smul]
  rw [placed_J_pair h u e,(P_comm Λ x).eq,mul_assoc x,rectangle_scalar hr,mul_smul_comm,
    smul_mul_assoc] at hh
  exact (smul_left_injective ℝ (show x * P Λ * y ≠ 0 from by rw [← (P_comm _ _).eq];exact hne)
    hh.symm)

theorem link_present (h : m+1 ≤ n) (u : k+1 ≤ n)
    (hne : P Λ * incl h (E μ ν) * placed u Fin.revPerm (E α ξ) ≠ 0) :
    P Λ*incl (prev h) (P μ)*placed u Fin.revPerm (P ξ) ≠ 0 := by
  intro hz
  apply hne
  rw [E,E,map_mul,map_mul (placed _ _),nextAlg,incl_comp,← mul_assoc (P Λ),(P_comm Λ _).eq,
    mul_assoc (incl _ (P ν)) (P Λ),← mul_assoc _ (placed u Fin.revPerm (P ξ)),
    mul_assoc (incl _ (P ν)),hz,mul_zero,zero_mul]

theorem hole_split (h : m+1 ≤ n) (u : k+1 ≤ n)
    (hne : P Λ * incl h (P ν) * placed (prev u) Fin.revPerm (P α) ≠ 0) :
    ∃ μ ∈ parents ν, ∃ ξ ∈ children α,
      P Λ * incl h (E μ ν) * placed u Fin.revPerm (E α ξ) ≠ 0 := by
  by_contra! hz
  apply hne
  rw [← sum_parents ν,← placed_comp (Nat.le_succ k) u,← nextAlg,← sum_children α]
  simp only [map_sum,mul_sum,sum_mul]
  exact sum_eq_zero fun ξ hx => sum_eq_zero fun μ hm => hz μ hm ξ hx

theorem rectangle_mirror {m k : ℕ} {μ : m.Partition} {α : k.Partition}
    (h : m ≤ n) (u : k ≤ n) (e : m+k=n) (hr : ofPartition Λ = rect b p)
    (hne : P Λ * incl h (P μ) * placed u Fin.revPerm (P α) ≠ 0) :
    Mirror b p μ α := by
  induction m generalizing k with
  | zero =>
    rw [Nat.zero_add] at e
    subst k
    rw [placed_P_self] at hne
    by_cases he : α = Λ
    · subst α; exact mirror_zero hr
    exact (hne (by rw [(P_comm Λ _).eq,mul_assoc,P_orth (Ne.symm he),mul_zero])).elim
  | succ m ih =>
    have hu : k+1 ≤ n := by omega
    obtain ⟨β,hb,ξ,hξ,hy⟩ := hole_split h hu hne
    have ha := ih (μ := β) (prev h) hu (by omega) (α := ξ) (link_present h hu hy)
    have hi : ofPartition μ ≤ ofPartition Λ := by
      by_contra hh
      exact hne (by rw [off_shape _ _ _ hh,zero_mul])
    exact ha.step hb hξ ((le_iff_forall_rowLen_le.mp hi _).trans (rect_width hr))
      (content_pair h hu (by omega) hr hy)

end OrdinaryLieb.Exchange
