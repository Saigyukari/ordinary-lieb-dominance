module
public import OrdinaryLieb.ColorProbe

/-! Positive mixed spectral weights obtained by the filled-rectangle
identity. The weights are independent of the polynomial's evaluation point. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} [Fintype D] [DecidableEq D] {m k n : ℕ}

open YoungDiagram
variable {p r b : ℕ} {μ : m.Partition} {α : k.Partition} {Λ : (m+k).Partition}
  {y : Ket m D} {f : Ket r D}
def mixed (y : Ket m D) (f : Ket r D) (z : ℝ) := (-1:ℝ)^r * expected y f ((r:ℝ)-1-z)

theorem transfer_mixed {a : ℝ} (ha : Resolves D μ Λ a)
    (he : ofPartition Λ = rect (Fintype.card D) p) (hy : run (P μ) y = y)
    (hf : Boson f) (z : ℝ) :
    a * mixed y f z = ∑ i, expected (hole μ Λ i y) f (p+z) := by
  have h := boson_transfer ha he hy ((r:ℝ)-1-z) hf hf
  rw [show (p:ℝ)+r-1-(r-1-z) = p+z by ring,
    ← show Complex.ofReal ((-1:ℝ)^r) = (-1:ℂ)^r by simp] at h
  simpa only [expected,mixed,Complex.re_sum,mul_assoc,Complex.re_ofReal_mul] using
    congrArg Complex.re h.symm

def activeRows (b r : ℕ) (α : k.Partition) :=
  (univ : Finset (k+r).Partition).filter (fun ν => Horizontal α ν ∧ height ν ≤ b)

theorem row_valid {ν : (k+r).Partition} :
    ν ∈ activeRows b r α ↔ Horizontal α ν ∧ height ν ≤ b := by simp [activeRows]

theorem mass_vanish {x : Ket k D} (hx : run (P α) x=x) (hf : Boson f)
    {ν : (k+r).Partition} (hn : ν ∉ activeRows (Fintype.card D) r α) :
    mass x f ν = 0 := by
  by_cases h : Horizontal α ν
  · exact tall_mass (lt_of_not_ge fun hl => hn (row_valid.mpr ⟨h,hl⟩))
  exact off_mass hx hf h

theorem mixed_spectrum_aux (he : ofPartition Λ = rect (Fintype.card D) p)
    (hh : height μ ≤ Fintype.card D) (hw : width μ ≤ p) (hc : Mirror (Fintype.card D) p μ α)
    (hy : run (P μ) y = y) (hf : Boson f) :
    ∃ W : (k+r).Partition → ℝ, (∀ ν, 0 ≤ W ν) ∧
      (∑ ν ∈ activeRows (Fintype.card D) r α, W ν) = energy y * energy f ∧
      ∀ z, mixed y f z =
        ∑ ν ∈ activeRows (Fintype.card D) r α, W ν * charPoly α ν (p+z) := by
  obtain ⟨a,ha,hr⟩ := frame_sum D he hh hw
  let w (i) := mass (hole μ Λ i y) f
  have hz i (ν) (hn : ν ∉ activeRows (Fintype.card D) r α) : w i ν = 0 :=
    mass_vanish (hole_type he hc _ _) hf hn
  refine ⟨fun ν => (∑ i, w i ν)/a,fun ν => div_nonneg (sum_nonneg fun _ _ => energy_nonneg _) ha.le,
    ?_,fun z => ?_⟩
  · rw [← sum_div,sum_comm]
    have h i : ∑ ν ∈ activeRows (Fintype.card D) r α, w i ν = energy (hole μ Λ i y) * energy f :=
      (sum_subset (subset_univ _) (fun ν _ hn => hz i ν hn)).trans (mass_sum _ _)
    simp only [h,← sum_mul,hole_energy hr hy]
    field_simp
  rw [← mul_div_cancel_left₀ (mixed ..) ha.ne',transfer_mixed hr he hy hf]
  simp only [div_mul_eq_mul_div,← sum_div,sum_mul]
  rw [sum_comm (s:=activeRows _ _ _)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [expected_sum (hole_type he hc _ _) hf]
  symm
  exact (sum_subset (subset_univ _) (fun ν _ hn => by rw [hz i ν hn,zero_mul])).trans
    (sum_congr rfl fun ν _ => mul_comm _ _)


theorem mixed_spectrum {y : Ket m (Fin b)} {f : Ket r (Fin b)}
    (hh : height μ ≤ b) (hw : width μ ≤ p)
    (hy : run (P μ) y = y) (hf : Boson f) :
    ∃ (k : ℕ) (α : k.Partition) (W : (k+r).Partition → ℝ), Mirror b p μ α ∧
      (∀ ν, 0 ≤ W ν) ∧ (∑ ν ∈ activeRows b r α, W ν) = energy y * energy f ∧
      ∀ z, mixed y f z = ∑ ν ∈ activeRows b r α, W ν * charPoly α ν (p+z) := by
  let k := b*p-m
  have hc : (rect b p).card = m+k := by
    have ha : m ≤ b*p := by
      rw [← card_ofPartition μ,← card_rect]
      exact card_le_card (inside_rect hh hw)
    rw [card_rect]
    unfold k;omega
  let Λ := (rect b p).toPartition hc
  have he : ofPartition Λ = rect b p := ofPartition_toPartition _
  obtain ⟨α,hα⟩ := mirror_exists he hh hw
  have h := mixed_spectrum_aux (Λ:=Λ) (p:=p) (α:=α) (by rw [Fintype.card_fin];exact he)
    (by rw [Fintype.card_fin];exact hh) hw (by rw [Fintype.card_fin];exact hα) hy hf
  rw [Fintype.card_fin] at h
  obtain ⟨W,hW⟩ := h
  exact ⟨k,α,W,hα,hW⟩

end OrdinaryLieb.Slots
