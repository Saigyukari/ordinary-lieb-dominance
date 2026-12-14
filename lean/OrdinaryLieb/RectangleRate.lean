module
public import OrdinaryLieb.ChainRates

/-! Exact exchange feedback on a rectangle. No hook products are
needed to identify its forward rates. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Finset YoungDiagram Young
variable {m n h w : ℕ} {Λ : n.Partition} {ν : (m+1).Partition} {μ : (m+2).Partition}

theorem cond_scalar {p x : A n} {t : ℝ} (ht : tr Λ p ≠ 0) (he : P Λ*x = t • P Λ) :
    cond Λ p x = t := by
  have hh := congrArg (fun z => reg (z*p)) he
  rw [mul_assoc,reg_P_mul,smul_mul_assoc,map_smul,smul_eq_mul,reg_P_mul,
    tr_comm,mul_left_comm t] at hh
  rw [cond_def,mul_left_cancel₀ (pl_pos Λ).ne' hh,mul_comm t,inv_mul_cancel_left₀ ht]

theorem rectangle_scalar (he : ofPartition Λ = rect h w) (i : Fin n) :
    P Λ * Z i = (w-h:ℝ) • P Λ := by
  cases n with
  | zero => exact i.elim0
  | succ k =>
    apply scalar_field
    intro ρ hρ
    obtain ⟨z,hz,_,e⟩ := has_content hρ
    rw [he] at hz
    obtain ⟨hi,hj⟩ := mem_rect.mp hz.mem
    have hu := hz.right_notMem
    have hv := hz.below_notMem
    simp only [mem_rect] at hu hv
    have h₁ : z.1+1 = h := by omega
    have h₂ : z.2+1 = w := by omega
    rw [e,cellContent_def,← h₁,← h₂]
    push_cast
    ring

theorem W_rectangle (he : ofPartition Λ = rect h w) (hl : m+2 ≤ n)
    (hp : paths ν Λ ≠ 0) (hμ : μ ∈ children ν) :
    W Λ ν μ = (h+c ν μ)*(w-c ν μ) := by
  have ha (ρ : m.Partition) (hρ : ρ ∈ parents ν) : d Λ (prev hl) ν ρ = (w-h:ℝ) :=
    cond_scalar (tag_ne _ hp hρ) (rectangle_scalar he _)
  have hb (ρ : m.Partition) (hρ : ρ ∈ parents ν) :
      ell ρ ν * y Λ (prev hl) ν ρ * K ρ ν μ =
      (w-h-c ν μ)*(ell ρ ν * K ρ ν μ) + ell ρ ν := by
    rw [y_eq _ hp hρ,ha ρ hρ,K]
    have hh := sub_ne_zero.mpr (c_ne hρ (mem_parents.mpr (mem_children.mp hμ)))
    field_simp
    ring
  have hn : (n:ℝ) = (h:ℝ)*w := by
    exact_mod_cast (card_ofPartition Λ).symm.trans ((congrArg YoungDiagram.card he).trans
      (card_rect _ _))
  rw [W_eq hl hp hμ,sum_congr rfl hb,sum_add_distrib,← mul_sum,axial_balance hμ,
    ell_total,hn]
  ring

end OrdinaryLieb.Exchange

namespace OrdinaryLieb.Chains
open Finset YoungDiagram Young Exchange
variable {x y u v : YoungDiagram} {h w : ℕ}

theorem rate_rectangle (hx : 0 < x.card) (hy : y ∈ heads x) (he : y ≤ rect h w) :
    rate x y (rect h w) = (h+alpha x y)*(w-alpha x y) := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  obtain ⟨ha,hb⟩ := mem_heads.mp hy
  rw [hm] at hb
  let ν := x.toPartition hm
  let μ := y.toPartition hb
  let Λ := (rect h w).toPartition (card_rect h w)
  have hx' : ofPartition ν = x := ofPartition_toPartition _
  have hy' : ofPartition μ = y := ofPartition_toPartition _
  have hr : ofPartition Λ = rect h w := ofPartition_toPartition _
  have hp := paths_pos (ν := ν) (Λ := Λ) (by rw [hx',hr]; exact ha.trans he)
  have hl := rank_le he
  rw [hb,card_rect] at hl
  have hμ : μ ∈ children ν := mem_children.mpr (by rwa [hx',hy'])
  rw [← hx',← hy',← hr,rate_eq Λ hl hμ,W_rectangle hr hl hp.ne' hμ,alpha_eq]

theorem rate_upper (hx : 0 < x.card) (hy : y ∈ heads x) (hs : x ≤ u)
    (he : u ≤ rect h w) (hr : y ≤ rect h w) :
    rate x y u ≤ (h+alpha x y)*(w-alpha x y) := by
  rw [← rate_rectangle hx hy hr]
  exact rate_mono (mem_heads.mp hy).1 hs he

theorem rate_none (hy : ¬ y ≤ u) : rate x y u = 0 := by
  rw [rate,flux,volume_zero hy,zero_div,zero_div]

end OrdinaryLieb.Chains
