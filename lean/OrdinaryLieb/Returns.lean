module
public import OrdinaryLieb.Paths

/-! The exact binomial transform of squared skew dimensions and the
two probability kernels associated with a restriction. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Young
open TauCeti Equiv Module Finset YoungDiagram Growth
open scoped Classical
variable {m n : ℕ}

def R (μ : n.Partition) (m : ℕ) : ℝ :=
  (m.factorial : ℝ) * squares m μ / (degree μ : ℝ)^2

def down (μ : n.Partition) (ν : m.Partition) : ℝ :=
  (degree ν : ℝ) * paths ν μ / degree μ

def up (ν : m.Partition) (μ : n.Partition) : ℝ :=
  (m.factorial : ℝ) * degree μ * paths ν μ / (n.factorial * (degree ν : ℝ))

def pl (μ : n.Partition) : ℝ := (degree μ : ℝ)^2 / n.factorial

theorem pos (μ : n.Partition) : (0:ℝ) < degree μ := by exact_mod_cast degree_pos μ

theorem pl_pos (μ : n.Partition) : 0 < pl μ := by
  have := pos μ
  unfold pl
  positivity

theorem pl_total (n : ℕ) : ∑ μ : n.Partition, pl μ = 1 := by
  unfold pl
  rw [← sum_div]
  exact (div_eq_iff (by positivity : (n.factorial:ℝ) ≠ 0)).mpr (by
    rw [one_mul]; exact_mod_cast degree_squares n)

theorem balance (μ : n.Partition) (ν : m.Partition) :
    pl μ * down μ ν = pl ν * up ν μ := by
  have h := (pos μ).ne'
  have h' := (pos ν).ne'
  have hm := (show (0:ℝ) < m.factorial by positivity).ne'
  unfold pl down up
  field_simp

theorem down_total (h : m ≤ n) (μ : n.Partition) :
    ∑ ν : m.Partition, down μ ν = 1 := by
  unfold down
  rw [← sum_div, div_eq_iff (pos μ).ne',one_mul]
  simp_rw [mul_comm (degree _ : ℝ)]
  exact_mod_cast (degree_paths h μ).symm

theorem up_total (h : m ≤ n) (ν : m.Partition) :
    ∑ μ : n.Partition, up ν μ = 1 := by
  have := pos ν
  unfold up
  rw [← sum_div, div_eq_iff (by positivity),one_mul]
  simp_rw [mul_assoc, ← mul_sum]
  rw [mul_comm, mul_comm (n.factorial:ℝ)]
  exact_mod_cast degree_growth h ν

theorem R_roundtrip (μ : n.Partition) (m : ℕ) :
    (∑ ν : m.Partition, down μ ν * up ν μ) = pl μ * R μ m := by
  have h := (pos μ).ne'
  unfold pl R squares
  simp only [Nat.cast_sum,Nat.cast_pow,mul_sum,sum_div]
  apply sum_congr rfl
  intro ν _
  have h' := (pos ν).ne'
  unfold down up
  field_simp

theorem R_subgroup (μ : n.Partition) (s : Finset (Fin n)) :
    (∑ σ : Perm (Fin n), if σ.supportFinset ⊆ s then
       Complex.normSq (score (S μ) σ) else 0) = R μ s.card := by
  let e := s.equivFin.symm.permCongr
  let f := fun g => Perm.ofSubtype (e g)
  have he (g) : (f g).cycleType = g.cycleType := by
    rw [show f g = Perm.ofSubtype (s.equivFin.symm.permCongr g) from rfl,
        Perm.cycleType_ofSubtype,Perm.cycleType_permCongr]
  have h : s.card ≤ n := by simpa using card_le_univ s
  rw [sum_restricted s (fun g => Complex.normSq (score (S μ) g)),
    ← e.sum_comp (fun g => Complex.normSq (score (S μ) (Perm.ofSubtype g)))]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,conj_score,score_inv,
    ← sq]
  simp only [score, ← X_char, div_pow, ← sum_div, R,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_natCast]
  exact congrArg (· / (degree μ:ℂ)^2) (square_paths h μ f he)

theorem returns_binomial (μ : n.Partition) (u : ℝ) :
    returns (S μ) u = ∑ m ∈ range (n+1), keepProb n u m * R μ m := by
  rw [returns_retention]
  simp_rw [R_subgroup, maskWeight,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin]
  rw [sum_powerset_apply_card (fun m => u^m * (1-u)^(n-m) * R μ m),
      card_univ, Fintype.card_fin]
  exact sum_congr rfl fun m _ => by rw [nsmul_eq_mul, keepProb]; ring

theorem R_one_le (h : m ≤ n) (μ : n.Partition) : 1 ≤ R μ m := by
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq
    (s := univ (α := Fin n)) (n := m) (by simpa using h)
  rw [← hs, ← R_subgroup]
  have ha (g : Perm (Fin n)) (_ : g ∈ univ) :
      (0:ℝ) ≤ if g.supportFinset ⊆ s then Complex.normSq (score (S μ) g) else 0 :=
    by split <;> first | exact Complex.normSq_nonneg _ | exact le_rfl
  simpa using single_le_sum ha (mem_univ (1 : Perm (Fin n)))

theorem R_mono (h : m ≤ n) (hr : r ≤ m) (μ : n.Partition) : R μ r ≤ R μ m := by
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq
    (s := univ (α := Fin n)) (n := m) (by simpa using h)
  obtain ⟨t,ht,he⟩ := exists_subset_card_eq (s := s) (n := r) (by rwa [hs])
  rw [← hs, ← he, ← R_subgroup, ← R_subgroup]
  apply sum_le_sum
  intro g _
  by_cases hg : g.supportFinset ⊆ t
  · rw [ite_eq_left hg, ite_eq_left (hg.trans ht)]
  rw [ite_eq_right hg]
  split <;> first | exact Complex.normSq_nonneg _ | exact le_rfl

end OrdinaryLieb.Young
