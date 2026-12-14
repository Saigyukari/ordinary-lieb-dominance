module
public import OrdinaryLieb.RegularTable
public import OrdinaryLieb.RegularOdds
public import OrdinaryLieb.EndpointTable
public import OrdinaryLieb.EvenExceptions
public import OrdinaryLieb.OddExceptions
public import OrdinaryLieb.OddMiddle

/-! The uniform width comparison for each of the small height ranges. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d : ℕ} {x t : ℝ} {μ : m.Partition} {S : Finset ℕ}


open Checks

theorem width_parity (b : ℕ) : Even b ∨ Even (b-1) := by
  simp only [Nat.even_iff]
  omega

theorem band12 (hw : 12 ≤ b) : Uniform b 10 := by
  by_cases h : b < 18
  · interval_cases b
    · exact even12at12
    · exact odd12at13
    · exact even12at14
    · exact odd12at15
    · exact even12at16
    exact odd12at17
  rcases width_parity b with he|he
  · exact even12 (by omega) he
  exact oddFrom12 (by rw [Nat.even_iff] at he;omega) he

theorem small_width (hb : 2 ≤ b) (hw : b ≤ 11) : Uniform b ((b:ℝ)-2) := by
  interval_cases b <;> norm_num
  · exact base2
  · exact base3
  · exact base4
  · exact base5
  · exact base6
  · exact base7
  · exact even8at8
  · exact base9
  · exact even10at10
  exact odd11at11

theorem low_height {h : ℕ} (hh : 2 ≤ h) (ht : h ≤ 12) (hw : h ≤ b) :
    AllTypes b (h-1) := by
  intro m μ
  by_cases hb : 12 ≤ b
  · exact (band12 hb).types hh (by linarith [show (h:ℝ) ≤ 12 by exact_mod_cast ht])
      (by linarith [show (12:ℝ) ≤ b by exact_mod_cast hb]) μ
  exact (small_width (hh.trans hw) (by omega)).types hh
    (by linarith [show (h:ℝ) ≤ b by exact_mod_cast hw]) (by linarith) μ

theorem band13 (hw : 17 ≤ b) : Uniform b 11 := by
  rcases width_parity b with he|he
  · by_cases hv : b=18
    · subst b;exact even13at18
    exact even13 (by rw [Nat.even_iff] at he;omega) he
  have hv : b=17 ∨ b=19 ∨ b=21 ∨ 23 ≤ b := by rw [Nat.even_iff] at he;omega
  rcases hv with rfl|rfl|rfl|hv
  · exact odd13at17
  · exact odd13at19
  · exact odd13at21
  exact oddFrom13 hv he

theorem band14 (hw : 21 ≤ b) : Uniform b 12 := by
  rcases width_parity b with he|he
  · exact even14 (by rw [Nat.even_iff] at he;omega) he
  have hv : b=21 ∨ b=23 ∨ b=25 ∨ 27 ≤ b := by rw [Nat.even_iff] at he;omega
  rcases hv with rfl|rfl|rfl|hv
  · exact odd14at21
  · exact odd14at23
  · exact odd14at25
  exact oddFrom14 hv he

theorem band15 (hw : 25 ≤ b) : Uniform b 13 := by
  rcases width_parity b with he|he
  · exact even15 (by rw [Nat.even_iff] at he;omega) he
  have hv : b=25 ∨ b=27 ∨ b=29 ∨ 31 ≤ b := by rw [Nat.even_iff] at he;omega
  rcases hv with rfl|rfl|rfl|hv
  · exact odd15at25
  · exact odd15at27
  · exact odd15at29
  exact oddFrom15 hv he

theorem band16 (hw : 29 ≤ b) : Uniform b 14 := by
  rcases width_parity b with he|he
  · exact even16 (by rw [Nat.even_iff] at he;omega) he
  have hv : b=29 ∨ b=31 ∨ b=33 ∨ 35 ≤ b := by rw [Nat.even_iff] at he;omega
  rcases hv with rfl|rfl|rfl|hv
  · exact odd16at29
  · exact odd16at31
  · exact odd16at33
  exact oddFrom16 hv he

theorem band17 (hw : 33 ≤ b) : Uniform b 15 := by
  rcases width_parity b with he|he
  · exact even17 (by rw [Nat.even_iff] at he;omega) he
  have hv : b=33 ∨ b=35 ∨ b=37 ∨ 39 ≤ b := by rw [Nat.even_iff] at he;omega
  rcases hv with rfl|rfl|rfl|hv
  · exact odd17at33
  · exact odd17at35
  · exact odd17at37
  exact oddFrom17 hv he

theorem band18 (hw : 37 ≤ b) : Uniform b 16 := by
  rcases width_parity b with he|he
  · exact even18 (by rw [Nat.even_iff] at he;omega) he
  exact odd18 hw he

theorem band19 (hw : 39 ≤ b) : Uniform b 17 := by
  rcases width_parity b with he|he
  · exact even19 (by rw [Nat.even_iff] at he;omega) he
  exact odd19 hw he

theorem band20 (hw : 41 ≤ b) : Uniform b 18 := by
  rcases width_parity b with he|he
  · exact even20 (by rw [Nat.even_iff] at he;omega) he
  exact odd20 hw he

theorem band21 (hw : 43 ≤ b) : Uniform b 19 := by
  rcases width_parity b with he|he
  · exact even21 (by rw [Nat.even_iff] at he;omega) he
  exact odd21 hw he

theorem band22 (hw : 47 ≤ b) : Uniform b 20 := by
  rcases width_parity b with he|he
  · exact even22 (by rw [Nat.even_iff] at he;omega) he
  exact odd22 hw he

theorem band23 (hw : 51 ≤ b) : Uniform b 21 := by
  rcases width_parity b with he|he
  · exact even23 (by rw [Nat.even_iff] at he;omega) he
  exact odd23 hw he

theorem band24 (hw : 55 ≤ b) : Uniform b 22 := by
  rcases width_parity b with he|he
  · exact even24 (by rw [Nat.even_iff] at he;omega) he
  exact odd24 hw he

end OrdinaryLieb.Spectral
