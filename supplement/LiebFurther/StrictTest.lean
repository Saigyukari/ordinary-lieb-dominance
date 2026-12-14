module
public import LiebFurther.SymmetricGap
public import OrdinaryLieb.Dominance
public import Mathlib.LinearAlgebra.Matrix.IsDiag

/-! An identity for averaging over all label choices. The regular trace fixes
the coefficient sum and permits an arbitrary common centering. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical ComplexOrder
variable {m k n b s : ℕ}
variable {μ : m.Partition} {ν Λ : n.Partition} {H : Matrix (Fin n) (Fin n) ℂ}

theorem average_excess (H : Matrix (Fin n) (Fin n) ℂ)
    (ε : Bool) {x : A n} (hz : reg x = 0) (c : ℝ) :
    (Fintype.card (SG n):ℝ) *
        (∑ ν : n.Partition, pl ν * tr ν x * (excess H (shape ε ν) - c)) =
      ∑ g : SG n, (testVal ε (H.submatrix g g) x).re := by
  let a : ℝ := Fintype.card (SG n)
  have he : centralSum x = ∑ ν : n.Partition, (a * tr ν x) • P ν := by
    conv_lhs => rw [← one_mul (centralSum x),← sum_P n,sum_mul]
    exact sum_congr rfl fun ν _ => by rw [P_central ν (centralSum_comm _),tr_centralSum]
  have hm : ∑ g : SG n, (testVal ε (H.submatrix g g) x).re =
      (testVal ε H (centralSum x)).re := by
    rw [centralSum,map_sum,Complex.re_sum]
    exact sum_congr rfl fun g _ => by rw [test_conj]
  rw [hm,he,map_sum,Complex.re_sum]
  simp only [excess,mul_sub,sum_sub_distrib,← sum_mul,← reg_decomp,hz,zero_mul,sub_zero]
  rw [mul_sum]
  exact sum_congr rfl fun ν _ => by
    rw [map_smul,test_P,Complex.real_smul,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    change (a * _) = _
    ring

theorem center_at {ε : Bool} {x : A n} (ha : H.PosSemidef)
    (hp : OnProducts ε x) (hz : reg x = 0) (c : ℝ) :
    0 ≤ ∑ ν : n.Partition, pl ν * tr ν x * (excess H (shape ε ν) - c) := by
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (Fintype.card (SG n):ℝ))
  rw [average_excess H ε hz c]
  exact sum_nonneg fun g _ => hp _ (ha.submatrix _)

theorem choose_pair {x y i j : Fin n} (hxy : x ≠ y) (hij : i ≠ j) :
    ∃ g : SG n, g x = i ∧ g y = j := by
  let p := swap x i
  have hp : p x = i := swap_apply_left _ _
  have he : i ≠ p y := by rw [← hp];exact p.injective.ne hxy
  refine ⟨swap (p y) j * p, ?_, ?_⟩
  · rw [Perm.mul_apply,hp,swap_apply_of_ne_of_ne he hij]
  rw [Perm.mul_apply,swap_apply_left]

theorem row_reg (h : m ≤ n) (μ : m.Partition) (hs : 0 < s) :
    reg (rowDifference h μ s) = 0 := by
  rw [rowDifference,map_sub,rowFilter_reg _ _ (falling_neg hs _),
    rowFilter_reg _ _ (falling_self _),sub_self]

theorem two_row_pos {H : Matrix (Fin (m+b)) (Fin (m+b)) ℂ} (ha : H.PosSemidef)
    (hd : ∀ i, H i i ≠ 0) (i : Fin m) (j : Fin b)
    (hp : H (Fin.castAdd b i) (Fin.natAdd m j) ≠ 0) (hh : height μ ≤ 1) :
    0 < (testVal false H (rowDifference (cut m b) μ 1)).re := by
  obtain ⟨W,V,he,_⟩ := splitGram (m:=m) (k:=b) ha
  have hn (i) : ip (W i) (W i) ≠ 0 := (he i i) ▸ hd i
  rw [rowDifference,map_sub,Complex.sub_re,sub_pos,Nat.add_sub_cancel_left,
    test_filter W he,test_filter W he,run_one_row μ hh,Nat.cast_one]
  apply sym_gap (Fin.pos j)
  exact cross_pos (fun _ => hn _) (fun _ => hn _) i j ((he _ _) ▸ hp)


theorem two_row_test (h : m ≤ n) (μ : m.Partition) :
    OnProducts false (rowDifference h μ 1) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
  intro H ha
  obtain ⟨W,V,he,_⟩ := splitGram (m:=m) (k:=b) ha
  rw [rowDifference,map_sub,Complex.sub_re,sub_nonneg,Nat.add_sub_cancel_left,
    test_filter W he,test_filter W he,Nat.cast_one,norm_alt,norm_sym]
  refine sum_le_sum fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  refine mul_le_mul_of_nonneg_right ?_ (B_nonneg _ _ hj')
  have he : |(-1:ℝ)^j| = 1 := by rw [abs_pow,abs_neg,abs_one,one_pow]
  exact ((le_abs_self _).trans_eq he).trans (by exact_mod_cast Nat.choose_pos hj')

theorem two_row_average (h : m ≤ n) (hh : height μ = 1) (hb : m < n)
    (ha : H.PosSemidef) (hd : ∀ i, H i i ≠ 0) (ho : ¬ H.IsDiag) :
    0 < ∑ ν : n.Partition, pl ν * tr ν (rowDifference h μ 1) * excess H ν := by
  have he := average_excess H false (row_reg h μ (by decide : 0 < 1)) 0
  simp only [shape,Bool.false_eq_true,ite_false,sub_zero] at he
  apply pos_of_mul_pos_right _ (Nat.cast_nonneg (α:=ℝ) (Fintype.card (SG n)))
  rw [he]
  apply sum_pos' (fun g _ => two_row_test h μ _ (ha.submatrix _))
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
  have hm : 0 < m := by
    have := width_bound μ.conjugate
    rw [width_conj,hh] at this
    exact this
  let x : Fin m := ⟨0,hm⟩
  let y : Fin b := ⟨0,by omega⟩
  unfold Matrix.IsDiag Pairwise at ho
  push Not at ho
  obtain ⟨i,j,hij,hp⟩ := ho
  obtain ⟨g,hx,hy⟩ := choose_pair (show Fin.castAdd b x ≠ Fin.natAdd m y by simp [Fin.ext_iff]; omega) hij
  refine ⟨g,mem_univ _,two_row_pos (ha.submatrix g) (fun _ => hd _) x y ?_ hh.le⟩
  rw [Matrix.submatrix_apply,hx,hy]
  exact hp

theorem ref_bound (h : m ≤ n) (hs : 0 < s) (hb : height μ = s)
    (f : n.Partition → ℝ) (hf : ∀ ν, height ν = s → f ν ≤ 0) :
    (∑ ν, pl ν * tr ν (rowFilter h μ (-(s:ℝ))) * f ν) ≤ 0 := by
  refine sum_nonpos fun ν _ => ?_
  rw [rowFilter_trace,pieri]
  by_cases a : Horizontal μ ν
  · rw [ite_eq_left a]
    by_cases hv : height ν ≤ s
    · refine mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (pl_pos _).le (mul_nonneg (ref_nonneg a hs hv) (fraction_pos _ _).le))
        (hf ν (le_antisymm hv ?_))
      rw [← hb]
      exact col_le_iff.mp a.sub 0
    rw [tall_zero hb.le (lt_of_not_ge hv),zero_mul,mul_zero,zero_mul]
  rw [ite_eq_right a,mul_zero,mul_zero,zero_mul]

theorem two_row_strict (hl : height Λ = 2) (ha : H.PosSemidef)
    (hd : ∀ i, H i i ≠ 0) (ho : ¬ H.IsDiag) : excess H Λ < 0 := by
  have h := Nat.sub_le n (width Λ)
  obtain ⟨μ,hμ,he⟩ := remove_top Λ rfl
  have hw := (col_pos Λ 0).mp (show 0 < height Λ by omega)
  have hm : height μ = 1 := by
    have hx := he 0 hw
    change height μ + 1 = height Λ at hx
    omega
  have ht := two_row_average h hm (by have := width_bound Λ;omega) ha hd ho
  simp only [rowDifference,map_sub,mul_sub,sub_mul,sum_sub_distrib] at ht
  have hl' : width Λ = n-(n-width Λ) := by have := width_bound Λ;omega
  rw [full_sum h hμ hl'] at ht
  have hf := ref_bound h (by decide : 0 < 1) hm (excess H) (fun ν _ =>
    (excess_iff ha ν).mpr (specht_dominance ν ha))
  exact neg_of_mul_neg_right (lt_of_lt_of_le (sub_pos.mp ht) hf)
    (mul_pos (pl_pos _) (mul_pos (norm_positive hl'.le le_rfl) (fraction_pos _ _))).le

end OrdinaryLieb.Exchange
