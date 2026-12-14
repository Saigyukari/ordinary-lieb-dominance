module
public import OrdinaryLieb.Optics

/-! Resampling exactly one mode using a rectangular matrix with orthonormal rows. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Gauss
open MeasureTheory Matrix Finset ComplexConjugate

variable {ι : Type*} [Fintype ι]

def corr (a b : ι → ℂ) := ∑ i, a i * conj (b i)

theorem corr_self (a : ι → ℂ) : corr a a = (energy a:ℂ) := by
  simp [corr,energy,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem corr_swap (a b : ι → ℂ) : corr a b = conj (corr b a) := by
  simp [corr,map_sum,mul_comm]

def refresh (a g : ι → ℂ) (u : ℂ) : ι → ℂ :=
  fun i => g i + (u-lin a g)*conj (a i)

theorem lin_refresh (b a g : ι → ℂ) (u : ℂ) :
    lin b (refresh a g u) = lin b g+(u-lin a g)*corr b a := by
  unfold lin refresh corr
  simp only [mul_add,sum_add_distrib,mul_sum]
  unfold lin
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem refresh_self {a : ι → ℂ} (ha : energy a = 1) (g : ι → ℂ) (u : ℂ) :
    lin a (refresh a g u) = u := by
  rw [lin_refresh,corr_self,ha,Complex.ofReal_one]
  ring

theorem join_law (ι κ : Type*) [Fintype ι] [Fintype κ] :
    MeasurePreserving (fun w : (ι → ℂ) × (κ → ℂ) => Sum.elim w.1 w.2)
      ((law ι).prod (law κ)) (law (ι ⊕ κ)) := by
  convert measurePreserving_sumPiEquivProdPi_symm
    (X := fun _ : ι ⊕ κ => ℂ) (fun _ => γ) using 1
  funext w i
  cases i <;> rfl

theorem refresh_law {a : ι → ℂ} (ha : energy a = 1) :
    MeasurePreserving (fun w => refresh a w.1 w.2) ((law ι).prod γ) (law ι) := by
  classical
  let P := vecMulVec (star a) a
  let T : Matrix ι Unit ℂ := Matrix.of fun i _ => conj (a i)
  let L := fromCols (1-P) T
  have hP : Pᴴ = P := by simp [P,conjTranspose_vecMulVec]
  have hd : a ⬝ᵥ star a = 1 := by
    change corr a a = 1
    rw [corr_self,ha,Complex.ofReal_one]
  have hp : P*P = P := by
    rw [show P = vecMulVec (star a) a from rfl,vecMulVec_mul_vecMulVec,hd,one_smul]
  have he : T*Tᴴ = P := by
    ext i j
    rw [Matrix.mul_apply]
    simp [T,P,vecMulVec]
  have hL : L*Lᴴ = 1 := by
    have hu : Lᴴ = fromRows (1-P)ᴴ Tᴴ := by
      ext i j
      cases i <;> rfl
    rw [hu]
    unfold L
    rw [fromCols_mul_fromRows,conjTranspose_sub,conjTranspose_one,hP,he,sub_mul,one_mul,
      mul_sub,mul_one,hp]
    abel
  have hg := (MeasurePreserving.id (law ι)).prod
    (measurePreserving_piUnique (fun _ : Unit => γ)).symm
  have hh := (orthogonal_rows _ hL).comp ((join_law ι Unit).comp hg)
  convert hh using 1
  funext w
  change refresh a w.1 w.2 = L *ᵥ Sum.elim w.1 (fun _ => w.2)
  unfold L
  rw [fromCols_mulVec,sub_mulVec,one_mulVec,vecMulVec_mulVec]
  funext i
  change refresh a w.1 w.2 i = w.1 i - conj (a i)*(a ⬝ᵥ w.1) + (T *ᵥ (fun _ => w.2)) i
  simp [T,mulVec,refresh,lin,dotProduct]
  ring

end OrdinaryLieb.Gauss
