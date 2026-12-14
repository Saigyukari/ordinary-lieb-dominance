module
public import OrdinaryLieb.TailTests

/-! The eight uniform ranges for the two-color estimate. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Energy.Line
open Envelope
variable {p : Line} {n h w : ℕ}

def row13 : Line := ⟨13, 0.231, 0.11, 0.200, 1.4, 0.09⟩
def row14 : Line := ⟨14, 0.429, 0.11, 0.230, 1.3237, 0.17⟩
def row15 : Line := ⟨15, 0.6, 0.11, 0.255, 1.2688, 0.24⟩
def row16 : Line := ⟨16, 0.75, 0.11, 0.279, 1.2276, 0.30⟩
def row17 : Line := ⟨17, 0.883, 0.11, 0.300, 1.1957, 0.352⟩
def row18 : Line := ⟨18, 1, 0.11, 0.3195, 1.1704, 0.398⟩
def row22 : Line := ⟨22, 1.25, 0.11, 0.360, 1.1071, 0.5⟩
def row25 : Line := ⟨25, 1.703, 0.125, 0.440, 1.0808, 0.65⟩

inductive Listed : Line → Prop
  | at13 : Listed row13
  | at14 : Listed row14
  | at15 : Listed row15
  | at16 : Listed row16
  | at17 : Listed row17
  | at18 : Listed row18
  | at22 : Listed row22
  | at25 : Listed row25

set_option maxHeartbeats 2000000 in
theorem Listed.analytic (e : Listed p) : Analytic p := by
  apply Test.check
  cases e <;> norm_num [Test,midTest,slopeTest,highTest,rate,N,reserve,radius,
    seriesTest,smallLog,splitLog,LogBound.low,LogBound.up,LogBound.P,LogBound.Q,
    row13,row14,row15,row16,row17,row18,row22,row25]

structure Applies (p : Line) (h w : ℕ) : Prop where
  listed : Listed p
  height : p.h₀ ≤ h
  width : (w:ℝ)-h ≤ h*p.t
  cut : p.δ = cutFraction h

theorem covering (r : Region h w) : ∃ p, Applies p h w := by
  have hl := r.height
  by_cases hs : h ≤ 17
  · have hw : (w:ℝ)+36 ≤ 4*h := by exact_mod_cast r.small hs
    have := r.small hs
    interval_cases h
    · refine ⟨_,.at13,?_,?_,?_⟩ <;> norm_num [row13,cutFraction] at hw ⊢
      linarith
    · refine ⟨_,.at14,?_,?_,?_⟩ <;> norm_num [row14,cutFraction] at hw ⊢
      linarith
    · refine ⟨_,.at15,?_,?_,?_⟩ <;> norm_num [row15,cutFraction] at hw ⊢
      omega
    · refine ⟨_,.at16,?_,?_,?_⟩ <;> norm_num [row16,cutFraction] at hw ⊢
      omega
    · refine ⟨_,.at17,?_,?_,?_⟩ <;> norm_num [row17,cutFraction] at hw ⊢
      linarith
  by_cases hm : h ≤ 21
  · have hh : (18:ℝ) ≤ h := by exact_mod_cast (show 18 ≤ h by omega)
    have hw : (w:ℝ) ≤ 2*h := by exact_mod_cast r.mid (by omega) hm
    refine ⟨_,.at18,?_,?_,?_⟩ <;> norm_num [row18,cutFraction,show h < 25 by omega] <;> linarith
  by_cases hn : h ≤ 24
  · have hh : (22:ℝ) ≤ h := by exact_mod_cast (show 22 ≤ h by omega)
    have hh' : (h:ℝ) ≤ 24 := by exact_mod_cast hn
    have hw : (w:ℝ)+42 ≤ 4*h := by exact_mod_cast r.next (by omega) hn
    refine ⟨_,.at22,?_,?_,?_⟩ <;> norm_num [row22,cutFraction,show h < 25 by omega] <;> linarith
  have hh : (25:ℝ) ≤ h := by exact_mod_cast (show 25 ≤ h by omega)
  have hw : 37*(w:ℝ) ≤ 100*h := by exact_mod_cast r.large (by omega)
  refine ⟨_,.at25,?_,?_,?_⟩ <;> norm_num [row25,cutFraction,show ¬h < 25 by omega] <;> linarith

end OrdinaryLieb.Energy.Line
