module
public import OrdinaryLieb.BosonTransfer

/-! Distinct occupied slots and the exact recurrence for their elementary
symmetric products. An already occupied slot gives the scalar inner product. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} [Fintype D] [DecidableEq D] {m k n : ℕ}

theorem add_site {I V : Type} [Fintype I] [DecidableEq I] [AddCommMonoid V] (j : ℕ)
    (f : Finset I → V) :
    ∑ s ∈ powersetCard j (univ : Finset I), ∑ i ∈ univ \ s, f (insert i s) =
      (j+1) • ∑ t ∈ powersetCard (j+1) univ, f t := by
  calc
    _ = ∑ t ∈ powersetCard (j+1) univ, ∑ _i ∈ t, f t := by
      rw [sum_sigma',sum_sigma']
      refine sum_bij' (fun z _ => ⟨insert z.2 z.1,z.2⟩) (fun z _ => ⟨z.1.erase z.2,z.2⟩)
        ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨s,i⟩ hz
        obtain ⟨hs,hi⟩ := mem_sigma.mp hz
        exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,(card_insert_of_notMem
          (mem_sdiff.mp hi).2).trans (congrArg Nat.succ (mem_powersetCard.mp hs).2)⟩,mem_insert_self ..⟩
      · rintro ⟨t,i⟩ hz
        obtain ⟨ht,hi⟩ := mem_sigma.mp hz
        exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by
          rw [card_erase_of_mem hi,(mem_powersetCard.mp ht).2,Nat.add_sub_cancel]⟩,
          mem_sdiff.mpr ⟨mem_univ _,notMem_erase _ _⟩⟩
      · rintro ⟨s,i⟩ hz
        have he : i ∉ s := (mem_sdiff.mp (mem_sigma.mp hz).2).2
        simp only [erase_insert he]
      rintro ⟨s,i⟩ hz
      have he : i ∈ s := (mem_sigma.mp hz).2
      simp only [insert_erase he]
    _ = _ := by
      rw [smul_sum]
      exact sum_congr rfl fun s hs => by rw [sum_const,(mem_powersetCard.mp hs).2]

variable (u v : D → ℂ)
def mask (s : Finset (Fin n)) : Mat n D :=
  s.noncommProd (op u v) (fun i _ j _ _ => op_comm u v i j)

def momentOp (s : Finset (Fin n)) (j : ℕ) : Mat n D := ∑ t ∈ powersetCard j s, mask u v t

theorem mask_empty : mask u v (∅ : Finset (Fin n)) = 1 := noncommProd_empty _ _
theorem mask_insert {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) :
    mask u v (insert i s) = op u v i * mask u v s := noncommProd_insert_of_notMem _ _ _ _ hi
theorem mask_hit {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s) :
    op u v i * mask u v s = ip u v • mask u v s := by
  have he : mask u v s = op u v i * mask u v (s.erase i) := (mul_noncommProd_erase _ hi _ _).symm
  rw [he,← mul_assoc,op_sq,smul_mul_assoc]

theorem mask_comm (s : Finset (Fin n)) (i : Fin n) : Commute (op u v i) (mask u v s) :=
  noncommProd_induction _ _ _ (Commute (op u v i)) (fun _ _ ha hb => ha.mul_right hb)
    (Commute.one_right _) (fun j _ => op_comm _ _ i j)

theorem moment_zero (s : Finset (Fin n)) : momentOp u v s 0 = 1 := by
  simp [momentOp,mask_empty]

theorem number_moment (n j : ℕ) :
    number u v n * momentOp u v univ j =
      ((j:ℂ)*ip u v) • momentOp u v univ j + ((j:ℂ)+1) • momentOp u v univ (j+1) := by
  have he (s : Finset (Fin n)) (hs : s ∈ powersetCard j univ) :
      number u v n * mask u v s =
      ((j:ℂ)*ip u v) • mask u v s + ∑ i ∈ univ \ s, mask u v (insert i s) := by
    rw [number,sum_mul,← sum_sdiff (subset_univ s),add_comm,
      sum_congr (s₁:=s) rfl (fun i hi => mask_hit u v hi),sum_const,(mem_powersetCard.mp hs).2,
      mul_smul,Nat.cast_smul_eq_nsmul]
    exact congrArg (_ + ·) (sum_congr rfl fun i hi => (mask_insert u v (mem_sdiff.mp hi).2).symm)
  rw [momentOp,mul_sum,sum_congr rfl he,sum_add_distrib,← smul_sum,add_site,
    ← Nat.cast_smul_eq_nsmul ℂ,Nat.cast_add,Nat.cast_one]
  rfl

end OrdinaryLieb.Slots
