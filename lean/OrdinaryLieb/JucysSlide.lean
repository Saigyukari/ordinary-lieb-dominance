module
public import OrdinaryLieb.JucysBlock

/-! A finite difference in the content polynomial. Inside the two symmetric
projections any one missing factor gives the same compressed operator, after
a unit shift in the factors to its left. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
open scoped Classical
variable {m n : ℕ} {p : A n}

structure SymmetricOn (p : A n) (s : Finset (Fin n)) : Prop where
  left : ∀ g, Inside s g → U g * p = p
  right : ∀ g, Inside s g → p * U g = p

theorem strip_symmetric (h : m ≤ n) (μ : m.Partition) (ν : n.Partition) :
    SymmetricOn (strip h μ ν) (unseen h) := by
  constructor
  · intro g hg
    conv_lhs => rw [← strip_sym' h μ ν,← mul_assoc,sym_left hg,strip_sym']
  intro g hg
  conv_lhs => rw [← strip_sym h μ ν,mul_assoc,sym_right hg,strip_sym]

theorem SymmetricOn.subset {a b : Finset (Fin n)} (hp : SymmetricOn p a) (h : b ⊆ a) :
    SymmetricOn p b :=
  ⟨fun _ hg => hp.left _ (hg.mono h),fun _ hg => hp.right _ (hg.mono h)⟩

theorem unseen_mono {l : ℕ} (k : l ≤ n) (h : m ≤ n) (he : l ≤ m) :
    unseen h ⊆ unseen k :=
  fun _ hi => (mem_unseen _ _).mpr (he.trans ((mem_unseen _ _).mp hi))

theorem s_inside (h : m+2 ≤ n) :
    ∃ g, Inside (unseen (show m ≤ n by omega)) g ∧ incl h (s m) = U g := by
  rw [s,incl_U,extend_swap]
  exact ⟨_,(Fixes.swap (m := m) (by simp) (by simp)).inside _,rfl⟩

theorem s_slide (m : ℕ) (t : ℝ) :
    s m * (t • (1:A (m+2)) - J (m+1)) =
      nextAlg ((t-1) • (1:A (m+1)) - J m) * s m + (s m - 1) := by
  rw [mul_sub,mul_smul_comm,mul_one,s_J,map_sub,map_smul,map_one,sub_mul,smul_mul_assoc,
    one_mul,sub_smul,one_smul]
  abel

theorem jm_slide (h : m+2 ≤ n) (t : ℝ) (x : A m)
    (hp : SymmetricOn p (unseen (show m ≤ n by omega))) :
    p * jm (show m+1 ≤ n by omega) t * incl (show m ≤ n by omega) x * p =
    p * jm h t * incl (show m+1 ≤ n by omega)
      (((t-1) • (1:A (m+1)) - J m) * nextAlg x) * p := by
  obtain ⟨g,hg,he⟩ := s_inside h
  have hl : p * jm h t * incl h (s m) = p * jm h t := by
    rw [mul_assoc,(jm_fixed h t _).eq,← mul_assoc,he,hp.right g hg]
  have hr : incl h (s m)*incl (show m ≤ n by omega) x * p = incl (show m ≤ n by omega) x*p := by
    have hc := (s_comm x).map (incl h)
    simp only [nextAlg,incl_comp] at hc
    rw [hc.eq,mul_assoc,he,hp.left g hg]
  rw [jm_first h,← mul_assoc p]
  conv_lhs => lhs;lhs;lhs;rw [← hl]
  rw [mul_assoc (p * jm h t),← map_mul,s_slide,map_add,map_mul,map_sub (incl h) (s m),map_one,nextAlg,
    incl_comp,mul_add,mul_sub,hl,mul_one,sub_self,add_zero,map_mul,nextAlg,incl_comp]
  simp only [mul_assoc]
  rw [← mul_assoc (incl h (s m)),hr]

theorem jm_difference {m : ℕ} (h : m+1 ≤ n) (t : ℝ) (x : A m)
    (hp : SymmetricOn p (unseen (show m ≤ n by omega))) :
    p * (jm (show m ≤ n by omega) t - jm (show m ≤ n by omega) (t-1)) *
        incl (show m ≤ n by omega) x * p =
    (n-m:ℝ) • (p * jm h t * incl (show m ≤ n by omega) x * p) := by
  by_cases he : m+1 = n
  · subst n
    rw [jm_single,jm_single,jm_refl,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,one_smul,
      sub_sub_sub_cancel_right,sub_smul,one_smul,sub_sub_cancel]
  have h' : m+2 ≤ n := by omega
  let y := ((t-1) • (1:A (m+1)) - J m)
  have hh := jm_difference (m := m+1) h' t (y * nextAlg x) (hp.subset (unseen_mono _ _ (Nat.le_succ m)))
  rw [← jm_slide h' t x hp] at hh
  have hd : jm (show m ≤ n by omega) t - jm (show m ≤ n by omega) (t-1) =
      jm h t + (jm h t - jm h (t-1))*incl h y := by
    rw [jm_first h,jm_first h,sub_mul]
    simp only [y,map_sub,map_smul,map_one,sub_smul,one_smul,mul_sub,mul_one]
    abel
  rw [hd,mul_add,add_mul,add_mul]
  simp only [nextAlg,map_mul,incl_comp,← mul_assoc] at hh ⊢
  rw [hh,Nat.cast_add,Nat.cast_one,show (n:ℝ)-m = 1+ (n-(m+1:ℝ)) by ring,add_smul,one_smul]
termination_by n-m

end OrdinaryLieb.Exchange
