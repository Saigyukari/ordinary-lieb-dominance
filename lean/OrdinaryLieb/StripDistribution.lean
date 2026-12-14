module
public import OrdinaryLieb.StripContents

/-! The marginal law of the first box of a symmetric strip, computed by
a difference of characteristic polynomials. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young YoungDiagram
open scoped Classical
variable {l m n : ℕ} {α : l.Partition} {μ : m.Partition} {ν : n.Partition}
  {p : A n}

def observeLine (p : A n) : A n →ₗ[ℝ] ℝ where
  toFun x := reg (p*x)/reg p
  map_add' x y := by rw [mul_add,map_add,add_div]
  map_smul' c x := by simp only [mul_smul_comm,map_smul,smul_eq_mul,RingHom.id_apply,mul_div_assoc]

theorem observeLine_eq (p x : A n) : observeLine p x = reg (p*x)/reg p := rfl
theorem observeLine_one (hp : 0 < reg p) : observeLine p 1 = 1 := by
  rw [observeLine_eq,mul_one,div_self hp.ne']

theorem observeLine_nonneg (hp : Proj p) {q : A n} (hq : Proj q) : 0 ≤ observeLine p q :=
  div_nonneg (reg_cross_nonneg hp hq) hp.nonneg

theorem observeLine_vanish (hp : Proj p) {q : A n} (hq : Proj q) (he : observeLine p q = 0) :
    p*q = 0 := by
  by_cases h : reg p = 0
  · rw [hp.zero h,zero_mul]
  exact cross_zero hp hq ((div_eq_zero_iff.mp he).resolve_right h)

theorem off_shape (h : m ≤ n) (μ : m.Partition) (ν : n.Partition)
    (he : ¬ ofPartition μ ≤ ofPartition ν) : P ν * incl h (P μ) = 0 :=
  no_path h ν μ (by by_contra hp;exact he (path_inclusion h hp))

theorem Line.terminal' {h : m ≤ n} (a : Line h μ ν p) : p * P ν = p := by
  rw [← (P_comm _ _).eq,a.terminal]

theorem Line.initial' {h : m ≤ n} (a : Line h μ ν p) : incl h (P μ) * p = p := by
  rw [← (a.fixed _).eq,a.initial]

theorem Line.sub_zero {h : l ≤ n} (a : Line h α ν p)
    (hl : l ≤ m) (hr : m ≤ n) (μ : m.Partition)
    (he : ¬ (ofPartition α ≤ ofPartition μ ∧ ofPartition μ ≤ ofPartition ν)) :
    p * incl hr (P μ) = 0 := by
  by_cases hb : ofPartition α ≤ ofPartition μ
  · rw [← a.terminal',mul_assoc,off_shape _ _ _ (fun ht => he ⟨hb,ht⟩),mul_zero]
  rw [← a.initial,← incl_comp hr hl,mul_assoc,← map_mul,← (P_comm _ _).eq,
    off_shape _ _ _ hb,map_zero,mul_zero]

theorem Line.sum_sub {h : l ≤ n} (a : Line h α ν p)
    (hl : l ≤ m) (hr : m ≤ n) {s : Finset m.Partition}
    (hs : ∀ μ : m.Partition, μ ∈ s ↔ ofPartition α ≤ ofPartition μ ∧ ofPartition μ ≤ ofPartition ν) :
    ∑ μ ∈ s, p * incl hr (P μ) = p := by
  rw [sum_subset (subset_univ _) (fun μ _ hm => a.sub_zero hl hr μ (mt (hs μ).mpr hm)),
    ← mul_sum,← map_sum,sum_P,map_one,mul_one]

theorem Line.omission {h : l ≤ n} (a : Line h α ν p) (k : l+1 ≤ n) (t : ℝ) :
    p * jm k t = ∑ β ∈ firsts α ν, charPoly β ν t • (p * incl k (P β)) := by
  conv_lhs => lhs;rw [← a.sum_sub (Nat.le_succ l) k (fun _ => first_iff)]
  rw [sum_mul]
  apply sum_congr rfl
  intro β _
  rw [mul_assoc,← (jm_fixed _ _ _).eq]
  conv_lhs => lhs;rw [← a.terminal']
  rw [mul_assoc,← mul_assoc (P ν),jm_scalar,mul_smul_comm,← mul_assoc,a.terminal']

def firstMass (k : m+1 ≤ n) (μ : m.Partition) (ν : n.Partition) (β : (m+1).Partition) :=
  observeLine (strip (show m ≤ n by omega) μ ν) (incl k (P β))

def lastMass (k : m ≤ n) (μ : m.Partition) (ν : (n+1).Partition) (ξ : n.Partition) :=
  observeLine (strip (k.trans (Nat.le_succ n)) μ ν) (nextAlg (P ξ))

theorem first_polynomial (k : m+1 ≤ n) (a : Horizontal μ ν) (t : ℝ) :
    charPoly μ ν t - charPoly μ ν (t-1) =
    ∑ β ∈ firsts μ ν, ((n-m:ℝ)*firstMass k μ ν β) * charPoly β ν t := by
  let h : m ≤ n := by omega
  let p := strip h μ ν
  have u : Line h μ ν p := strip_line h a
  have hh := congrArg reg (jm_difference k t 1 (strip_symmetric h μ ν))
  rw [map_one,mul_one,mul_one,mul_assoc,sub_mul,jm_absorb,jm_absorb,← sub_smul,
    mul_smul_comm,u.proj.square,map_smul,map_smul,reg_sandwich u.proj,u.omission k,
    map_sum,smul_eq_mul,smul_eq_mul,mul_sum] at hh
  apply mul_right_cancel₀ u.pos_reg.ne'
  rw [hh,sum_mul]
  apply sum_congr rfl
  intro β _
  rw [map_smul,smul_eq_mul,firstMass,observeLine_eq]
  change _ * (_ * reg (p*_)) = (_ * (reg (p*_) / reg p)) * _ * reg p
  field_simp [u.pos_reg.ne']


theorem first_total (k : m+1 ≤ n) (a : Horizontal μ ν) :
    ∑ β ∈ firsts μ ν, firstMass k μ ν β = 1 := by
  have u := strip_line (show m ≤ n by omega) a
  simp only [firstMass,observeLine_eq,← sum_div,← map_sum,
    u.sum_sub (Nat.le_succ m) k (fun _ => first_iff),div_self u.pos_reg.ne']

theorem last_total {ν : (n+1).Partition} (k : m ≤ n) (a : Horizontal μ ν) :
    ∑ ξ ∈ lasts μ ν, lastMass k μ ν ξ = 1 := by
  have u := strip_line (k.trans (Nat.le_succ n)) a
  simp only [lastMass,nextAlg,observeLine_eq,← sum_div,← map_sum,
    u.sum_sub k (Nat.le_succ n) (fun _ => last_iff),div_self u.pos_reg.ne']

theorem last_positive {ν : (n+1).Partition} (k : m ≤ n) (a : Horizontal μ ν) :
    ∃ ξ ∈ lasts μ ν, 0 < lastMass k μ ν ξ := by
  by_contra! h
  have hh := sum_nonpos h
  rw [last_total k a] at hh
  exact one_pos.not_ge hh

def residue (Y : Finset ℤ) (y : ℤ) :=
  ∏ z ∈ Y.erase y, ((y:ℝ)-1-z)/(y-z)

theorem first_residue (k : m+1 ≤ n) (a : Horizontal μ ν) {y : ℤ} (hy : y ∈ cs μ ν) :
    (∑ β ∈ firsts μ ν, if entry μ β = y then (n-m:ℝ)*firstMass k μ ν β else 0) =
      residue (cs μ ν) y := by
  let Y := cs μ ν
  let v := ∏ z ∈ Y.erase y, ((y:ℝ)-z)
  have hv : v ≠ 0 := prod_ne_zero_iff.mpr fun z hz => sub_ne_zero.mpr
    (Int.cast_injective.ne (Ne.symm (mem_erase.mp hz).1))
  have e := first_polynomial k a y
  have hz : charPoly μ ν y = 0 := by
    rw [a.poly]
    exact prod_eq_zero hy (sub_self _)
  have ht : charPoly μ ν (y-1:ℝ) = -(∏ z ∈ Y.erase y, ((y:ℝ)-1-z)) := by
    rw [a.poly,← mul_prod_erase _ _ hy,sub_right_comm,sub_self,zero_sub,neg_one_mul]
  rw [hz,ht,zero_sub,neg_neg] at e
  unfold residue
  rw [prod_div_distrib,eq_div_iff hv,e,sum_mul]
  refine sum_congr rfl fun β hb => ?_
  obtain ⟨hl,hr⟩ := first_iff.mp hb
  rw [(a.shorten hl hr).2.poly,← (a.first hb).2]
  split
  · rename_i he;rw [he]
  rename_i hn
  rw [prod_eq_zero (f := fun z : ℤ => (y:ℝ)-z) (mem_erase.mpr ⟨Ne.symm hn,hy⟩) (sub_self _),mul_zero,zero_mul]

end OrdinaryLieb.Exchange
