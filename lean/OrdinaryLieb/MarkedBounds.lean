module
public import OrdinaryLieb.Unused

/-! Bounds for the conditional moments of total and unobserved exchanges.
These hold for every individual attainable edge. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young YoungDiagram
variable {k m n h w : ℕ} {Λ : n.Partition} {ν : (m+1).Partition} {ρ : m.Partition}

theorem c_between (a : Window Λ h w) (hl : m+1 ≤ n) (hp : paths ν Λ ≠ 0)
    (hρ : ρ ∈ parents ν) : 1-(h:ℝ) ≤ c ρ ν ∧ c ρ ν ≤ (w:ℝ)-1 := by
  obtain ⟨i,hi,_,he⟩ := has_content hρ
  have ht := path_inclusion hl hp
  have hc := ((lt_colLen_zero_of_mem hi.mem).trans_le (colLen_le_of_le ht 0)).trans_le a.height
  have hr := (mem_iff_lt_rowLen.mp hi.mem).trans_le (((le_iff_forall_rowLen_le.mp ht _).trans
    ((ofPartition Λ).rowLen_anti _ _ (Nat.zero_le _))).trans a.width)
  rw [he,cellContent_def]
  push_cast
  have h1 : (i.1:ℝ)+1 ≤ h := by exact_mod_cast hc
  have h2 : (i.2:ℝ)+1 ≤ w := by exact_mod_cast hr
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i.1,Nat.cast_nonneg (α:=ℝ) i.2]

theorem c_terminal (a : Window ν h w) (hρ : ρ ∈ parents ν) : 0 ≤ c ρ ν := by
  obtain ⟨i,hi,_,he⟩ := has_content hρ
  have ha := a.core _ ((lt_colLen_zero_of_mem hi.mem).trans_le a.height)
  rw [hi.rowLen_eq_snd_add_one] at ha
  have ht := (lt_colLen_zero_of_mem hi.mem).trans_le a.height
  rw [he,cellContent_def]
  push_cast
  exact sub_nonneg.mpr (Nat.cast_le.mpr (by omega))

theorem Z_quadratic (a : Window Λ h w) {p : A n} (hq : Proj p) (ht : tr Λ p ≠ 0)
    (i : Fin n) (α β t : ℝ) (he : ∀ z : ℝ, 0 ≤ z → z ≤ (w:ℝ)-1 →
      0 ≤ α*z^2 + β*z + t) :
    0 ≤ α*cond Λ p (Z i * Z i) + β*cond Λ p (Z i) + t := by
  cases n with
  | zero => exact i.elim0
  | succ k =>
    let g := swap (Fin.last k) i
    have hj : placed le_rfl g (J k) = Z i := by
      rw [placed_eq,incl_refl,J,U_Z,show g (Fin.last k) = i by exact swap_apply_left _ _,
        mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
    rw [← hj,← map_mul (placed le_rfl g)]
    refine substate_quadratic hq ht le_rfl g α β t ?_
    intro μ hμ τ hτ
    have hm := (c_between a le_rfl hμ hτ).2
    rw [paths_self] at hμ
    have hf : μ = Λ := by by_contra hh; exact hμ (ite_eq_right hh)
    subst μ
    exact he _ (c_terminal a hτ) hm

theorem Y_quadratic (a : Window Λ h w) {p : A n} (hq : Proj p) (ht : tr Λ p ≠ 0)
    (hl : m+1 ≤ n) (α β t : ℝ) (he : ∀ z : ℝ, 1-(h:ℝ) ≤ z → z ≤ (w:ℝ)-1 →
      0 ≤ α*z^2 + β*z + t) :
    0 ≤ α*cond Λ p (Y hl * Y hl) + β*cond Λ p (Y hl) + t := by
  let k := n-(m+1)
  have hk : k+1 ≤ n := by omega
  rw [← placed_J hl hk (by omega),← map_mul (placed hk Fin.revPerm)]
  refine substate_quadratic hq ht hk Fin.revPerm α β t ?_
  intro μ hμ τ hτ
  exact he _ (c_between a hk hμ hτ).1 (c_between a hk hμ hτ).2

theorem tag_ne (hl : m+1 ≤ n) (hp : paths ν Λ ≠ 0) (hρ : ρ ∈ parents ν) :
    tr Λ (tagE hl ρ ν) ≠ 0 := by
  rw [tag_tr]
  exact (mul_pos (mass_pos hp) (down_pos hρ)).ne'

theorem d_bounds (a : Window Λ h w) (hl : m+1 ≤ n) (hp : paths ν Λ ≠ 0)
    (hρ : ρ ∈ parents ν) : 0 ≤ d Λ hl ν ρ ∧ d Λ hl ν ρ ≤ (w:ℝ)-1 := by
  have hz := Z_quadratic a (tag_proj _ _ _) (tag_ne hl hp hρ) (marked hl) 0
  constructor
  · simpa only [d,mark,observe,zero_mul,one_mul,zero_add,add_zero] using hz 1 0 (fun z ho _ => by simpa)
  · unfold d mark observe
    linarith [hz (-1) (w-1) (fun z _ hi => by linarith)]

theorem variance_le (a : Window Λ h w) (hl : m+1 ≤ n) (hp : paths ν Λ ≠ 0)
    (hρ : ρ ∈ parents ν) :
    variance Λ hl ν ρ ≤ ((w:ℝ)-1)^2/4 := by
  have hz := Z_quadratic a (tag_proj _ _ _) (tag_ne hl hp hρ) (marked hl) (-1) (w-1) 0
    (fun z ho hi => by nlinarith [mul_nonneg ho (sub_nonneg.mpr hi)])
  unfold variance v d mark observe
  nlinarith only [hz,sq_nonneg (2*cond Λ (tagE hl ρ ν) (Z (marked hl)) - ((w:ℝ)-1))]

theorem B_le_line (a : Window Λ h w) (hl : m+1 ≤ n) (hp : paths ν Λ ≠ 0)
    (hρ : ρ ∈ parents ν) :
    B Λ hl ν ρ ≤ ((w:ℝ)-1)*(h-1) + (w-h:ℝ)*y Λ hl ν ρ := by
  have hz := Y_quadratic a (tag_proj _ _ _) (tag_ne hl hp hρ) hl (-1) (w-h)
    ((w-1)*(h-1)) (fun z ho hi =>
      by nlinarith [mul_nonneg (sub_nonneg.mpr ho) (sub_nonneg.mpr hi)])
  unfold B y observe
  linarith

theorem B_bounds (a : Window Λ h w) (hl : m+1 ≤ n) (hp : paths ν Λ ≠ 0)
    (hρ : ρ ∈ parents ν) :
    (y Λ hl ν ρ)^2 ≤ B Λ hl ν ρ ∧ B Λ hl ν ρ ≤ ((w:ℝ)-1)^2 := by
  refine ⟨by rw [B_eq hl hp hρ]; exact le_add_of_nonneg_left (variance_nonneg ..),?_⟩
  have hw : (h:ℝ) ≤ w := Nat.cast_le.mpr a.hw
  have hz := Y_quadratic a (tag_proj _ _ _) (tag_ne hl hp hρ) hl (-1) 0 ((w-1)^2)
    (fun z ho hi => by nlinarith [mul_nonneg (show 0 ≤ (w:ℝ)-1+z by linarith) (sub_nonneg.mpr hi)])
  unfold B observe
  linarith

end OrdinaryLieb.Exchange
