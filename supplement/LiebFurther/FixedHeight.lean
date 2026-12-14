module
public import LiebFurther.StrictTest

/-! Both convex comparisons go down exactly one height. We use a common
upper bound on that level to transport strictness, including at singular matrices. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical ComplexOrder
variable {m k n b s : ℕ}
variable {l w : ℕ} {α : l.Partition} {μ : m.Partition} {ν Λ : n.Partition}
  {τ : (m+1).Partition} {H : Matrix (Fin n) (Fin n) ℂ} {c : ℝ}

theorem last_row_test_at (c : ℝ) (k : l ≤ m) (h : m ≤ n) (e : l+n=m+m) (ht : m<n)
    (a : Horizontal α μ) (ha : H.PosSemidef) :
    0 ≤ ∑ ν : n.Partition, if Horizontal μ ν then
      (-1:ℝ)^(n-m) * degree ν * Elim.Z (cs μ ν) (cs α μ) * (excess H ν.conjugate-c) else 0 := by
  have hh := center_at ha (matched_nonneg k h e (strip k α μ))
    (matching_reg k h e ht (strip_proj _ _ _)) c
  apply nonneg_of_mul_nonneg_right _ (show 0 < (degree α:ℝ)/n.factorial from div_pos (pos α) (by positivity))
  rw [mul_sum]
  convert hh using 1
  exact sum_congr rfl fun ν _ => by rw [matching_trace k h e a];simp [shape,ite_mul,mul_ite,mul_assoc]

theorem flow_step_at (c : ℝ) (ha : H.PosSemidef)
    (hm : m<n) (k : l+n=m+m) (a : Horizontal α μ) (r : Raise w μ τ) :
    ∑ y ∈ cs α μ, Elim.coeff (cs α μ) y (nextContent μ w) *
        flow w τ ((cs α μ).erase y) (fun ν => (excess H ν.conjugate-c)) ≤
    flow w μ (cs α μ) (fun ν => (excess H ν.conjugate-c)) := by
  have he := last_row_test_at c (show l ≤ m by omega) hm.le k hm a ha
  apply sub_nonneg.mp
  convert he using 1
  unfold flow
  simp only [mul_sum]
  rw [sum_comm,← sum_sub_distrib]
  refine sum_congr rfl fun ν _ => ?_
  have hh := congrArg (· * (excess H ν.conjugate-c)) (slice_step a r hm ν)
  simpa only [ite_mul,zero_mul,sub_mul,sum_mul,mul_assoc] using hh.symm

theorem flow_pos_at {l m : ℕ} {α : l.Partition} {μ : m.Partition}
    {H : Matrix (Fin n) (Fin n) ℂ} (ha : H.PosSemidef) (hv : 0 < excess H Λ.conjugate-c)
    (d : Stage w μ Λ) (k : l+n=m+m) (a : Horizontal α μ) (h : col μ w = col α w) :
    0 < flow w μ (cs α μ) (fun ν => excess H ν.conjugate-c) := by
  by_cases hm : m=n
  · subst m
    have ht : cs α μ = ∅ := card_eq_zero.mp (by rw [a.card];omega)
    rw [ht,d.finish,flow_end]
    exact mul_pos (pos Λ) hv
  have hn : m<n := lt_of_le_of_ne d.le hm
  obtain ⟨τ,hr,ds⟩ := d.step hn
  apply lt_of_lt_of_le _ (flow_step_at c ha hn k a hr)
  have hp (y) (hy : y ∈ cs α μ) (hs : y-1 ∉ cs α μ) :
      0 < Elim.coeff (cs α μ) y (nextContent μ w) *
        flow w τ ((cs α μ).erase y) (fun ν => excess H ν.conjugate-c) := by
    obtain ⟨η,hη,hc,hz⟩ := d.advance hn k a h hr hy hs
    rw [← hz]
    exact mul_pos (Elim.high (fun _ => d.above a h) hy hs) (flow_pos_at ha hv ds (by omega) hη hc)
  have hs : (cs α μ).Nonempty := card_pos.mp (by rw [a.card];omega)
  apply sum_pos'
  · intro y hy
    by_cases he : y-1 ∈ cs α μ
    · rw [Elim.coeff_zero he,zero_mul]
    exact (hp _ hy he).le
  exact ⟨_,min'_mem _ hs,hp _ (min'_mem _ hs) fun he => (sub_lt_self _ one_pos).not_ge
    (min'_le _ _ he)⟩
termination_by n-m

theorem last_comparison_at (ha : H.PosSemidef)
    (hw : width Λ = w+1) (hp : col Λ w ≤ w)
    (hv : ∀ ν : n.Partition, height ν = w → excess H ν ≤ c) :
    excess H Λ.conjugate ≤ c := by
  obtain ⟨m,μ,d,he⟩ := initial_stage hw
  obtain ⟨l,α,b⟩ := bottom_exists (d.full_width he) (Nat.sub_le w (col Λ w))
  have hk : l+n=m+m := by
    have := d.le
    have := d.atCol
    have := b.size
    omega
  by_contra! ht
  have hh := flow_pos_at ha (sub_pos.mpr ht) d hk b.horizontal (he.trans (b.tail _ le_rfl).2.symm)
  apply hh.not_ge
  apply sum_nonpos
  intro ν _
  by_cases hw : col ν w = col μ w
  · have hν : width ν ≤ w := (col_zero _ _).mp (hw.trans he)
    by_cases hd : Horizontal μ ν
    · have hr : width μ ≤ width ν := le_iff_forall_rowLen_le.mp hd.sub 0
      rw [d.full_width he] at hr
      exact mul_nonpos_of_nonneg_of_nonpos (b.slice_nonneg _)
        (sub_nonpos.mpr (hv _ (by rw [height_conj];omega)))
    rw [slice,ite_eq_right (fun h => hd h.1),zero_mul]
  rw [slice,ite_eq_right (fun h => hw h.2),zero_mul]


theorem first_comparison_at (h : m ≤ n) (a : Horizontal μ Λ) (hw : width Λ = n-m)
    (hs : 0 < s) (hb : height μ = s) (ha : H.PosSemidef)
    (hp : OnProducts false (rowDifference h μ s))
    (hv : ∀ ν : n.Partition, height ν = s → excess H ν ≤ c) :
    excess H Λ ≤ c := by
  have hh := center_at ha hp (row_reg h μ hs) c
  simp only [rowDifference,map_sub,mul_sub _ (tr _ _) (tr _ _),sub_mul,shape,Bool.false_eq_true,ite_false,
    sum_sub_distrib] at hh
  rw [full_sum h a hw] at hh
  have he := ref_bound h hs hb (fun ν => excess H ν-c) (fun ν ht => sub_nonpos.mpr (hv ν ht))
  by_contra! ht
  exact (mul_pos (mul_pos (pl_pos _) (mul_pos (norm_positive hw.le le_rfl) (fraction_pos _ _)))
    (sub_pos.mpr ht)).not_ge ((sub_nonneg.mp hh).trans he)

theorem upper_below_zero (h : ∀ ν : n.Partition, height ν = s → excess H ν < 0) :
    ∃ c : ℝ, c < 0 ∧ ∀ ν : n.Partition, height ν = s → excess H ν ≤ c := by
  let T := univ.filter fun ν : n.Partition => height ν = s
  by_cases he : T.Nonempty
  · obtain ⟨η,hη,hm⟩ := exists_max_image T (excess H) he
    exact ⟨_,h _ (mem_filter.mp hη).2,fun ν hv => hm ν (mem_filter.mpr ⟨mem_univ _,hv⟩)⟩
  exact ⟨-1,neg_one_lt_zero,fun ν hv => False.elim (he ⟨ν,mem_filter.mpr ⟨mem_univ _,hv⟩⟩)⟩

/-- Outside the analytic region, the highest score at the preceding height
bounds every score at this height. No numerical margin is lost. -/
theorem next_height (hh : height Λ = s+1) (hs : 1 ≤ s) (ha : H.PosSemidef)
    (hv : ∀ ν : n.Partition, height ν = s → excess H ν ≤ c) :
    excess H Λ ≤ c ∨
      Window Λ (height Λ) (width Λ) ∧ Envelope.Region (height Λ) (width Λ) := by
  have he : width Λ.conjugate = s+1 := (width_conj Λ).trans hh
  by_cases ht : col Λ.conjugate s ≤ s
  · left
    simpa only [Nat.Partition.conjugate_conjugate] using last_comparison_at ha he ht hv
  have hu (i : ℕ) (hi : i < height Λ) : height Λ ≤ (ofPartition Λ).rowLen i := by
    rw [col,ofPartition_conjugate,colLen_transpose] at ht
    rw [hh]
    exact (lt_of_not_ge ht).trans_le ((ofPartition Λ).rowLen_anti i s (by omega))
  have hb : height Λ ≤ width Λ := hu 0 (by omega)
  by_cases hr : Envelope.Region (height Λ) (width Λ)
  · exact Or.inr ⟨⟨by omega,le_rfl,le_rfl,hu⟩,hr⟩
  left
  obtain ⟨μ,hμ,hx⟩ := remove_top Λ rfl
  have h' := Nat.sub_le n (width Λ)
  have hw : width Λ = n-(n-width Λ) := by have := width_bound Λ;omega
  have ha' : height μ = s := by
    have hh' := hx 0 (by omega)
    change height μ + 1 = height Λ at hh'
    omega
  have hμ' : width μ ≤ width Λ := le_iff_forall_rowLen_le.mp hμ.sub 0
  have hp : AllTypes (width Λ) (height Λ-1) := Spectral.outside _ _ (by omega : 2 ≤ height Λ) hb hr
  rw [show height Λ-1 = s by omega,hw] at hp
  exact first_comparison_at h' hμ hw hs ha' ha
    (AllTypes.first_row h' (hμ'.trans hw.le) ha'.le (by omega) hp) hv

end OrdinaryLieb.Exchange
