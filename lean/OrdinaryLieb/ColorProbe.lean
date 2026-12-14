module
public import OrdinaryLieb.ProbePrefix

/-! Keeping q color classes forces width at most q. Each surviving mark
is counted by the same binomial coefficient. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} [Fintype D] [DecidableEq D] {m k n : ℕ}

open YoungDiagram
variable {b q l : ℕ} {c : Coloring n b} {S : Finset (Fin b)} {y : Ket n D}
  {Λ : n.Partition} {K : ℝ}

theorem B_zero (V : Fin b → D → ℂ) (j : ℕ) : B (0:Ket m D) V j = 0 := by
  simp only [B_eq,probe,ip_zero_left,mul_zero,sum_const_zero,Complex.zero_re]

theorem Alternates.move (ha : Alternates c y) (g : SG n) :
    Alternates (c ∘ (⇑g⁻¹)) (orbit y g) := by
  intro f hf
  have hg : g⁻¹*f*g ∈ stays c := by
    apply stays_iff.mpr
    funext i
    have h := congrFun (stays_iff.mp hf) (g i)
    simpa [Perm.mul_apply] using h
  have he : f*g = g*(g⁻¹*f*g) := by group
  have hs : sgn true (g⁻¹*f*g) = sgn true f := by
    simpa only [inv_inv] using sgn_conj true g⁻¹ f
  rw [orbit,← run_mul,← map_mul,he,map_mul,run_mul,ha _ hg,hs,run,mulVec_smul];rfl

theorem selected_move (c : Coloring n b) (S : Finset (Fin b)) (g : SG n) :
    selected (c ∘ (⇑g⁻¹)) S = (selected c S).image g := by
  ext i
  rw [mem_selected,mem_image,Function.comp_apply]
  refine ⟨fun h => ⟨g⁻¹ i,(mem_selected _ _ _).mpr h,by simp⟩,?_⟩
  rintro ⟨j,hj,rfl⟩
  simpa using (mem_selected _ _ _).mp hj

theorem front_bound {c : Coloring (m+k) b} {y : Ket (m+k) D} {Λ : (m+k).Partition}
    (hy : run (P Λ) y=y) (ha : Alternates c y) (hs : S.card=q)
    (h : selected c S = front m k)
    (hb : q ≤ b) (hl : l ≤ q) (hp : ShortBounds D Λ q l K) (hk : 0 < K)
    (V : Fin b → D → ℂ) :
    (q.choose l:ℝ) * BOn y V (front m k) q ≤ (b.choose l:ℝ) * K * BOn y V (front m k) l := by
  obtain ⟨a,he⟩ := prefix_coloring hs h
  rw [B_front,B_front,mul_sum,mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [← B_shapes V (atEnd y w) q,← B_shapes V (atEnd y w) l,mul_sum,mul_sum]
  refine sum_le_sum fun μ _ => ?_
  by_cases hi : ofPartition μ ≤ ofPartition Λ
  · by_cases hw : width μ ≤ q
    · exact full_probe (by rw [← run_mul,P_sq]) hw hi hb hl hp hk V
    rw [(ha.atEnd he w).width (lt_of_not_ge hw),B_zero,B_zero,mul_zero,mul_zero]
  rw [atEnd_off hy w μ hi,B_zero,B_zero,mul_zero,mul_zero]

theorem selected_bound (hy : run (P Λ) y=y) (ha : Alternates c y) (hs : S.card=q)
    (hb : q ≤ b) (hl : l ≤ q) (hp : ShortBounds D Λ q l K) (hk : 0 < K)
    (V : Fin b → D → ℂ) :
    (q.choose l:ℝ) * BOn y V (selected c S) q ≤ (b.choose l:ℝ) * K * BOn y V (selected c S) l := by
  have hu : (selected c S).card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
  obtain ⟨m,k,hn,hc⟩ : ∃ m k, n=m+k ∧ (selected c S).card=m :=
    ⟨_,n-(selected c S).card,(Nat.add_sub_of_le hu).symm,rfl⟩
  subst n
  have hh : (selected c S).card = (front m k).card := by
    rw [front,card_map,card_univ,Fintype.card_fin,hc]
  obtain ⟨g,hg⟩ := perms_move hh
  have he := front_bound (orbit_type hy g) (ha.move g) hs
    ((selected_move c S g).trans hg) hb hl hp hk V
  rw [← hg,orbit,BOn_perm,BOn_perm] at he
  exact he


theorem alternating_bound (hy : run (P Λ) y=y) (ha : Alternates c y)
    (hb : q ≤ b) (hl : l ≤ q) (hp : ShortBounds D Λ q l K) (hk : 0 < K)
    (V : Fin b → D → ℂ) :
    B y V q ≤ (b.choose q:ℝ) * K * B y V l := by
  have he := sum_le_sum (s:=picks b q) fun S hS => selected_bound hy ha
    (mem_powersetCard.mp hS).2 hb hl hp hk V
  rw [← mul_sum,← mul_sum,colors_sum ha _ (le_refl q),colors_sum ha _ hl,Nat.sub_self,
    Nat.choose_zero_right,Nat.cast_one,one_mul] at he
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.choose_pos hl) : (0:ℝ)<q.choose l)
  exact he.trans_eq (by
    rw [mul_assoc (b.choose q:ℝ),← mul_assoc (q.choose l:ℝ),mul_comm (q.choose l:ℝ),← Nat.cast_mul,
      Nat.choose_mul hl,Nat.cast_mul]
    ring)

theorem contraction (hy : run (P Λ) y=y) (hw : width Λ ≤ b)
    (hb : q ≤ b) (hl : l ≤ q) (hp : ShortBounds D Λ q l K) (hk : 0 < K)
    (V : Fin b → D → ℂ) :
    B y V q ≤ (b.choose q:ℝ) * K * B y V l := by
  have he (c : Coloring n b) : run (P Λ) (run (alt c) y) = run (alt c) y := by
    rw [← run_mul,(P_comm _ _).eq,run_mul,hy]
  apply le_of_mul_le_mul_left _ (wt_narrow hw)
  rw [← B_colors V hy,mul_left_comm (cellsWt _ _ _),← B_colors V hy,mul_sum]
  exact sum_le_sum fun c _ => (mul_le_mul_of_nonneg_left
    (alternating_bound (he c) (alt_alternates c y) hb hl hp hk V) (count_pos c).le).trans_eq
      (mul_left_comm _ _ _)

end OrdinaryLieb.Slots
