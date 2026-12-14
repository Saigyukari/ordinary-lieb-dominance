module
public import OrdinaryLieb.InitialWidth
public import OrdinaryLieb.OpposingSlopes

/-! Rational algebra for the common columns in the two tangent arguments. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d w : ℕ} {x t y : ℚ}


namespace Checks

def rise (a c : ℚ) := c/(a*(a+c))
def grow (a c : ℚ) := 1+c/a
def tr (b i : ℕ) := (b:ℚ)+i-1
def g (b q l : ℕ) (x y : ℚ) :=
  total (fun i => rise (tr b i-y) (b+x+1)) (b-q) (q-l-(b-q))
def k (b q l : ℕ) (y : ℚ) :=
  total (fun i => rise ((q:ℚ)-i+y) (slack b l)) (b-q) (q-l-(b-q))
def amp (b q l : ℕ) (x y : ℚ) :=
  r b x q * product (fun i => grow (tr b i-y) (b+x+1) / grow (tr b i) (b+x+1))
    (b-q) (q-l-(b-q))
def price (b q l : ℕ) (x y : ℚ) :=
  product (fun i => f q (upper b q l) i x) 0 (b-q) *
    product (fun i => f q (upper b q l) i y) (b-q) (q-l-(b-q))
def credit (b q l : ℕ) (x t y : ℚ) :=
  t * a b x l / ((binom b q:ℚ)*price b q l x y) * v b q

theorem cast_g (hd : b-q ≤ q-l) (x y : ℚ) : (g b q l x y : ℝ) = gTotal b q l x y := by
  rw [g,cast_total,Nat.add_sub_of_le hd]
  simp [rise,tr,gTotal,overlap,gSlope,slope,edge]

theorem cast_k (hd : b-q ≤ q-l) (y : ℚ) : (k b q l y : ℝ) = kTotal b q l y := by
  rw [k,cast_total,Nat.add_sub_of_le hd]
  simp [rise,kTotal,overlap,kSlope,slope,payBase]

theorem cast_amp (hd : b-q ≤ q-l) (x y : ℚ) :
    (amp b q l x y : ℝ) = amplified b q l x y := by
  rw [amp,Rat.cast_mul,cast_r,cast_prod,Nat.add_sub_of_le hd]
  simp [grow,tr,amplified,boost,overlap,gain,bump,edge]

theorem cast_price (hd : b-q ≤ q-l) (x y : ℚ) :
    (price b q l x y : ℝ) = profileCost b q l x y := by
  rw [price,Rat.cast_mul,cast_range,cast_prod,Nat.add_sub_of_le hd]
  simp only [cast_f,profileCost,toll,overlap]

theorem cast_credit (hd : b-q ≤ q-l) (x t y : ℚ) :
    (credit b q l x t y : ℝ) = rebate b q l x t y := by
  simp only [credit,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,binom_eq,cast_a,
    cast_price hd,cast_v,rebate]

theorem cast_total_le {f : ℕ → ℚ} {F : ℕ → ℝ}
    (hf : ∀ l ∈ Ico 1 (1+w), (f l : ℝ) = F l) (h : total f 1 w ≤ x) :
    ∑ l ∈ Ico 1 (1+w), F l ≤ (x:ℝ) := by
  have he := (Rat.cast_le (K:=ℝ)).mpr h
  rwa [cast_total,sum_congr rfl hf] at he

theorem cast_total_ge {f : ℕ → ℚ} {F : ℕ → ℝ}
    (hf : ∀ l ∈ Ico 1 (1+w), (f l : ℝ) = F l) (h : x ≤ total f 1 w) :
    (x:ℝ) ≤ ∑ l ∈ Ico 1 (1+w), F l := by
  have he := (Rat.cast_le (K:=ℝ)).mpr h
  rwa [cast_total,sum_congr rfl hf] at he

end Checks

end OrdinaryLieb.Spectral
