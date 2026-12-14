module
public import OrdinaryLieb.FullProbe

/-! The signed color resolution. Antisymmetrizing each color class gives
an orthogonal projection. Summing with stabilizer weights closes the signed tensor trace. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} [Fintype D] [DecidableEq D] {m k n : ℕ}

variable {b : ℕ}
abbrev Coloring (n b : ℕ) := Fin n → Fin b
def stays (c : Coloring n b) := univ.filter (fun g : SG n => c ∘ g = c)
def count (c : Coloring n b) := ((stays c).card:ℝ)
def alt (c : Coloring n b) : A n := (count c)⁻¹ • ∑ g ∈ stays c, sgn true g • U g

variable {g h : SG n} {c : Coloring n b}
theorem stays_iff : g ∈ stays c ↔ c ∘ g = c := by simp [stays]
theorem stay_mul (hg : g ∈ stays c) (hh : h ∈ stays c) : g*h ∈ stays c := by
  apply stays_iff.mpr
  change c ∘ g ∘ h = _
  rw [← Function.comp_assoc,stays_iff.mp hg,stays_iff.mp hh]
theorem stay_inv (hg : g ∈ stays c) : g⁻¹ ∈ stays c := by
  apply stays_iff.mpr
  funext i
  exact (show c (g (g⁻¹ i)) = c i by simp).symm.trans
    (congrFun (stays_iff.mp hg) (g⁻¹ i)) |>.symm
theorem count_pos (c : Coloring n b) : 0<count c :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨1,stays_iff.mpr rfl⟩)
theorem sgn_sq (g : SG n) : sgn true g * sgn true g = 1 := by
  simpa only [sgn_inv] using (sgn_mul true g g⁻¹).symm.trans
    (by rw [mul_inv_cancel,sgn_one])

theorem alt_sign (hg : g ∈ stays c) : U g * alt c = sgn true g • alt c := by
  rw [alt,mul_smul_comm,smul_comm (sgn true g),mul_sum]
  apply congrArg ((count c)⁻¹ • ·)
  rw [smul_sum]
  refine sum_bij (fun k _ => g*k) (fun _ hk => stay_mul hg hk)
    (fun _ _ _ _ h => mul_left_cancel h)
    (fun k hk => ⟨g⁻¹*k,stay_mul (stay_inv hg) hk,mul_inv_cancel_left _ _⟩)
    (fun k _ => ?_)
  rw [mul_smul_comm,← map_mul,sgn_mul,smul_smul,← mul_assoc,sgn_sq,one_mul]

theorem alt_proj (c : Coloring n b) : Proj (alt c) where
  self := by
    rw [alt,map_smul,map_sum]
    refine congrArg ((count c)⁻¹ • ·) (sum_bij (fun g _ => g⁻¹)
      (fun _ hg => stay_inv hg) (fun _ _ _ _ h => inv_injective h)
      (fun k hk => ⟨k⁻¹,stay_inv hk,inv_inv _⟩) (fun g _ => ?_))
    rw [map_smul,dag_U,sgn_inv]
  square := by
    have he (g) (hg : g ∈ stays c) : (sgn true g • U g)*alt c = alt c := by
      rw [smul_mul_assoc,alt_sign hg,smul_smul,sgn_sq,one_smul]
    conv_lhs => lhs;rw [alt]
    rw [smul_mul_assoc,sum_mul,sum_congr rfl he,sum_const,← Nat.cast_smul_eq_nsmul ℝ]
    exact inv_smul_smul₀ (count_pos c).ne' _

theorem alt_sum (b n : ℕ) :
    ∑ c : Coloring n b, count c • alt c = wt (Nat.zero_le n) true b := by
  apply Exchange.ext
  intro g
  have he (c : Coloring n b) : atG g (count c • alt c) = if c ∘ g = c then sgn true g else 0 := by
    rw [alt,smul_inv_smul₀ (count_pos c).ne',map_sum]
    simp only [map_smul,atG_U,smul_eq_mul,mul_ite,mul_one,mul_zero,sum_ite_eq',stays_iff]
  rw [map_sum,sum_congr rfl (fun c _ => he c),← reg_right _ g]
  apply Complex.ofReal_injective
  have ht := trace_sign (Fin b) true (U g⁻¹)
  rw [Fintype.card_fin] at ht
  rw [← ht,signAct_U,sgn_inv,trace,Complex.ofReal_sum]
  refine sum_congr rfl fun c _ => ?_
  have h0 : c ∘ ⇑g⁻¹ = c ↔ c ∘ g = c := by
    constructor
    · intro h;simpa only [inv_inv] using stays_iff.mp (stay_inv (stays_iff.mpr h))
    exact fun h => stays_iff.mp (stay_inv (stays_iff.mpr h))
  simp only [diag_apply,Matrix.smul_apply,act_U,h0,Complex.real_smul,mul_ite,mul_one,mul_zero,
    apply_ite Complex.ofReal,Complex.ofReal_zero]


theorem alt_resolve (ν : n.Partition) (b : ℕ) :
    ∑ c : Coloring n b, count c • (P ν * alt c) = cellsWt true b ν • P ν := by
  simp only [← mul_smul_comm,← mul_sum,alt_sum,wt_total]

theorem alt_wide {ν : n.Partition} (hw : b < width ν) (c : Coloring n b) :
    P ν * alt c = 0 := by
  have he := congrArg reg (alt_resolve ν b)
  rw [wt_wide hw,zero_smul,map_zero,map_sum] at he
  simp only [map_smul,smul_eq_mul] at he
  have hz := (sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (count_pos x).le
    (reg_cross_nonneg (P_proj ν) (alt_proj x))).mp he c (mem_univ _)
  exact cross_zero (P_proj ν) (alt_proj _) ((mul_eq_zero.mp hz).resolve_left (count_pos _).ne')

def Alternates (c : Coloring n b) (y : Ket n D) :=
  ∀ g ∈ stays c, run (U g) y = sgn true g • y

theorem alt_alternates (c : Coloring n b) (y : Ket n D) : Alternates c (run (alt c) y) := by
  intro g hg
  rw [← run_mul,alt_sign hg,run_smul]

theorem Alternates.fixed {y : Ket n D} (ha : Alternates c y) : run (alt c) y = y := by
  have he g (hg : g ∈ stays c) : run (sgn true g • U g) y = y := by
    rw [run_smul,ha g hg,smul_smul,sgn_sq,one_smul]
  rw [alt,run_smul,run_sum,sum_congr rfl he,sum_const,← Nat.cast_smul_eq_nsmul ℝ]
  exact inv_smul_smul₀ (count_pos c).ne' _

theorem Alternates.width {y : Ket n D} (ha : Alternates c y) {ν : n.Partition}
    (hw : b < Exchange.width ν) : run (P ν) y = 0 := by
  rw [← ha.fixed,← run_mul,alt_wide hw,run_zero]

theorem Alternates.swap {y : Ket n D} (ha : Alternates c y) {i j : Fin n}
    (hi : i ≠ j) (he : c i=c j) : run (U (Equiv.swap i j)) y = -y := by
  have hc : Equiv.swap i j ∈ stays c := by
    apply stays_iff.mpr
    funext t
    by_cases h : t=i
    · subst t;simp [he]
    by_cases h' : t=j
    · subst t;simp [he]
    rw [Function.comp_apply,swap_apply_of_ne_of_ne h h']
  rw [ha _ hc,show sgn true (Equiv.swap i j) = -1 by simp [sgn,Perm.sign_swap hi],neg_one_smul]

end OrdinaryLieb.Slots
