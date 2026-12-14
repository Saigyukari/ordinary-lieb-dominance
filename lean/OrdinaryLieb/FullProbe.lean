module
public import OrdinaryLieb.Collective

/-! Reassembling the reduced probe and cancelling the binomial factors.
For an old shape of width at most q there is only one strip of size q. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} [Fintype D] [DecidableEq D] {m k n : ℕ}

variable {a b l q d r : ℕ} {K : ℝ}

theorem B_cut (y : Ket n D) (V : Fin b → D → ℂ) (e : n=m+k) (e' : b=r+k) :
    (n.factorial:ℝ) * B y V k =
      (n.choose k:ℝ) * ∑ g, ∑ i : Words r D,
        energy (pull e (slice (resize e' (built V)) i) (orbit y g)) := by
  subst n b
  exact B_average y V

theorem B_nonneg (y : Ket n D) (V : Fin b → D → ℂ) (h : k ≤ b) : 0 ≤ B y V k := by
  by_cases hn : n<k
  · rw [B_large _ _ hn]
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (n.factorial:ℝ))
  rw [B_cut y V (m:=n-k) (r:=b-k) (by omega) (by omega)]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => energy_nonneg _)

theorem B_missing {ν : n.Partition} {y : Ket n D} (hy : run (P ν) y=y)
    (V : Fin b → D → ℂ) (h : q ≤ b)
    (ho : ∀ α : (n-q).Partition, ¬ Horizontal α ν) : B y V q = 0 := by
  by_cases hn : n<q
  · rw [B_large _ _ hn]
  let e : n=n-q+q := by omega
  let e' : b=b-q+q := by omega
  have hb : Boson (resize e' (built V)) := by rw [resize_built];exact Boson.sym _
  apply mul_left_cancel₀ (by positivity : (n.factorial:ℝ) ≠ 0)
  rw [B_cut y V e e',mul_zero]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun g _ => sum_eq_zero fun i _ => ip_zero_iff.mpr ?_)
  rw [← run_one (pull e (slice (resize e' (built V)) i) (orbit y g)),← sum_P (n-q),run_sum]
  exact sum_eq_zero fun α _ => pull_off (hb.slice i) (orbit_type hy _) e (by omega) α (ho α)

theorem B_narrow {ν : n.Partition} {y : Ket n D} (hy : run (P ν) y=y)
    (V : Fin b → D → ℂ) (h : q ≤ b) (hw : width ν < q) : B y V q = 0 := by
  by_cases hn : n<q
  · rw [B_large _ _ hn]
  exact B_missing hy V h (fun _ a => by have := a.numCols;omega)

theorem all_slices {α : a.Partition} {ν : (a+d+l).Partition} {y : Ket (a+d+l) D}
    (hy : run (P ν) y=y) (ha : Horizontal α ν) (hw : width ν ≤ d+l)
    (hp : ProbeBound D α (d+l) d K) (hk : 0 < K) (V : Fin (r+(d+l)) → D → ℂ) :
    ((a+d).choose d:ℝ) *
        (∑ g, ∑ i : Words r D, energy (pull (assoc a d l) (slice (built V) i) (orbit y g))) ≤
      ((r+(d+l)).choose l:ℝ) * K *
        ∑ g, cutTest (orbit y g) (resize (assoc r d l).symm (built V)) := by
  have hs := sum_le_sum (s:=univ) fun i _ => collective ((Boson.sym _).slice i) hy ha hw hp hk
    (slice_rank V i) (Nat.choose_pos (by omega))
  simp only [← mul_sum] at hs
  conv_lhs at hs => rhs;rw [sum_comm]
  conv_rhs at hs => rhs;rw [sum_comm]
  simpa only [test_reduction,built] using hs

theorem full_probe_aux {α : a.Partition} {ν : (a+d+l).Partition} {y : Ket (a+d+l) D}
    (hy : run (P ν) y=y) (ha : Horizontal α ν) (hw : width ν ≤ d+l)
    (hp : ProbeBound D α (d+l) d K) (hk : 0 < K) (V : Fin (r+(d+l)) → D → ℂ) :
    ((d+l).choose l:ℝ) * B y V (d+l) ≤ ((r+(d+l)).choose l:ℝ) * K * B y V l := by
  let N := a+d+l
  have hh : (N.choose (d+l):ℝ) * ((d+l).choose l:ℝ) =
      (N.choose l:ℝ) * ((a+d).choose d:ℝ) := by
    rw [← Nat.cast_mul,Nat.choose_mul (by omega),show N-l=a+d by unfold N;omega,
      Nat.add_sub_cancel,Nat.cast_mul]
  have hq := B_cut y V (assoc a d l) (r:=r) rfl
  have hl := B_cut y V (m:=a+d) (k:=l) rfl (assoc r d l).symm
  have he := mul_le_mul_of_nonneg_left (all_slices hy ha hw hp hk V) (Nat.cast_nonneg (N.choose l))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((a+d+l).factorial:ℝ))
  rw [mul_left_comm, hq,← mul_assoc,mul_comm _ ((a+d+l).choose (d+l):ℝ),hh,mul_assoc,
    mul_left_comm ((a+d+l).factorial:ℝ),hl]
  exact he.trans_eq (by rw [mul_left_comm];rfl)


def ShortBounds (D : Type) [Fintype D] [DecidableEq D] {h : ℕ}
    (Λ₀ : h.Partition) (q l : ℕ) (K : ℝ) :=
  ∀ {a : ℕ} (α : a.Partition), width α ≤ q →
    (∀ i, Exchange.col α i ≤ Exchange.col Λ₀ i - 1) → ProbeBound D α q (q-l) K

theorem full_probe {h : ℕ} {Λ : h.Partition} {ν : n.Partition}
    {y : Ket n D} (hy : run (P ν) y=y)
    (hw : width ν ≤ q) (hi : YoungDiagram.ofPartition ν ≤ YoungDiagram.ofPartition Λ)
    (hb : q ≤ b) (hl : l ≤ q) (hp : ShortBounds D Λ q l K) (hk : 0 < K)
    (V : Fin b → D → ℂ) :
    (q.choose l:ℝ) * B y V q ≤ (b.choose l:ℝ) * K * B y V l := by
  rcases hw.eq_or_lt with hw|hw
  · obtain ⟨d,rfl⟩ : ∃ d, q=d+l := ⟨q-l,by omega⟩
    obtain ⟨r,rfl⟩ : ∃ r, b=r+(d+l) := ⟨b-(d+l),by omega⟩
    have ht := width_bound ν
    obtain ⟨a,rfl⟩ : ∃ a, n=a+d+l := ⟨n-(d+l),by omega⟩
    obtain ⟨α,ha⟩ : ∃ α : a.Partition, Horizontal α ν := by
      have he := (remove_top ν hw).choose_spec.1
      have hh : ∃ α : (a+d+l-(d+l)).Partition, Horizontal α ν := ⟨_,he⟩
      rw [show a+d+l-(d+l)=a by omega] at hh
      exact hh
    have hs := hp α ((YoungDiagram.le_iff_forall_rowLen_le.mp ha.sub 0).trans hw.le)
      (fun i => by rw [ha.thin_initial (by omega)];exact Nat.sub_le_sub_right (col_le_iff.mp hi i) _)
    rw [Nat.add_sub_cancel] at hs
    exact full_probe_aux hy ha hw.le hs hk V
  rw [B_narrow hy V hb hw,mul_zero]
  exact mul_nonneg (by positivity) (B_nonneg _ _ (hl.trans hb))

end OrdinaryLieb.Slots
