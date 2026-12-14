module
public import OrdinaryLieb.Profiles

/-! The price of the conditional second moment in the early regime. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Envelope.Profile
open Young Exchange
variable {p : Profile} {n h w m : ℕ} {z v q : ℝ}

theorem penalty_le {l s : ℝ} (a : Valid p) (hq : 1+p.z₀-p.u ≤ q)
    (hs : 0 ≤ s) (hl : 0 ≤ l) (hc : l ≤ 1) (hv : l ≤ 1/4+s^2)
    (hw : l ≤ p.α+(1-p.α)*s) :
    l*(l-2*q/p.C^2) ≤ penalty p.f (2*q/p.C^2) s := by
  rcases a.choice with hr | hr
  · rw [hr]; exact chord_rough hl hv hc
  have he : p.e₀ ≤ 2*q/p.C^2 :=
    (le_div_iff₀ (sq_pos_of_pos a.C)).mpr (by linarith [a.e_min])
  exact chord_sharp hr a.e₀ he hs hl hc hv hw

theorem negative_end {L R C α y b : ℝ} (hL : 0 ≤ L) (hR : L ≤ R)
    (hC : R ≤ C) (hα : L ≤ α*C) (hy : y^2 ≤ b) (hb : b ≤ R^2)
    (hl : b ≤ R*L+(R-L)*y) :
    b ≤ α*C^2+(1-α)*|y| * C := by
  have hs : |y| ≤ R := le_of_sq_le_sq (by rw [sq_abs]; exact hy.trans hb) (hL.trans hR)
  have ht := mul_le_mul_of_nonneg_left (le_abs_self y) (sub_nonneg.mpr hR)
  have hu := mul_le_mul_of_nonneg_right hC (add_nonneg hL (abs_nonneg y))
  have hv := mul_le_mul_of_nonneg_right hα (sub_nonneg.mpr (hs.trans hC))
  linarith

theorem scale_penalty (a : Valid p) {r y : ℝ} (hp : 0 < r) (q : ℝ) :
    (p.C*r)^4 * penalty p.f (2*q/p.C^2) (|y|/(p.C*r)) =
      (r^2)^2*p.rho q + r^2*p.beta q*y^2 := by
  have ht := a.C
  have hv (x : ℝ) : max 0 (x-2*q/p.C^2) = max 0 (x*p.C^2-2*q) / p.C^2 := by
    rw [← max_div_div_right (sq_nonneg p.C),zero_div,sub_div,mul_div_cancel_right₀ _ (by positivity)]
  rw [penalty,hv,hv,div_pow,sq_abs,rho,beta]
  field_simp

theorem abstract_cost (a : Valid p) {r y b N : ℝ} (hp : 0 < r) (hq : 1+p.z₀-p.u ≤ q)
    (hN : r^2*q ≤ N) (hy : y^2 ≤ b) (hb : b ≤ (p.C*r)^2)
    (hv : b ≤ (p.C*r)^2/4+y^2)
    (hw : b ≤ p.α*(p.C*r)^2+(1-p.α)*|y| * (p.C*r)) :
    (b-N)^2 ≤ N^2 + (r^2)^2*p.rho q + r^2*p.beta q*y^2 := by
  have ht := a.C
  have hz := (sq_nonneg _).trans hy
  have hf := penalty_le (s := |y|/(p.C*r)) (l := b/(p.C*r)^2) a hq (by positivity)
    (by positivity) ((div_le_one (by positivity)).mpr hb)
    (by rw [div_pow,sq_abs]; field_simp; linarith)
    (by field_simp; linarith)
  have hg := mul_le_mul_of_nonneg_left hf (show 0 ≤ (p.C*r)^4 by positivity)
  rw [scale_penalty a hp] at hg
  have he : (p.C*r)^4 * (b/(p.C*r)^2*(b/(p.C*r)^2-2*q/p.C^2)) =
      b*(b-2*r^2*q) := by field_simp
  rw [he] at hg
  linarith [mul_le_mul_of_nonneg_left hN hz]

variable {Λ : n.Partition} {ν : (m+1).Partition} {ρ : m.Partition}

theorem point_cost (s : Fits p n h w z) (a : Valid p) (hw : Window Λ h w)
    (hl : m+1 ≤ n) (hp : paths ν Λ ≠ 0) (hρ : ρ ∈ parents ν)
    (hq : 1+p.z₀-p.u ≤ q) (hN : (h:ℝ)^2*q ≤ n-(m+1:ℝ)) :
    (Exchange.B Λ hl ν ρ - (n-(m+1):ℝ))^2 ≤
      (n-(m+1):ℝ)^2 + ((h:ℝ)^2)^2*p.rho q + (h:ℝ)^2*p.beta q*y Λ hl ν ρ^2 := by
  have h₁ : 0 ≤ (h:ℝ)-1 := by linarith [s.height,a.h₀]
  have h₂ : (h:ℝ)-1 ≤ (w:ℝ)-1 := sub_le_sub (Nat.cast_le.mpr hw.hw) le_rfl
  obtain ⟨hy,hb⟩ := B_bounds hw hl hp hρ
  have hc := pow_le_pow_left₀ (h₁.trans h₂) s.right 2
  have hm := B_le_line hw hl hp hρ
  rw [show (w-h:ℝ) = (w-1:ℝ)-(h-1:ℝ) by ring] at hm
  apply abstract_cost a (s.h_pos a) hq hN hy (hb.trans hc) _
    (negative_end h₁ h₂ s.right s.left hy hb hm)
  rw [B_eq hl hp hρ]
  linarith [variance_le hw hl hp hρ]

theorem average_cost (s : Fits p n h w z) (a : Valid p) (hw : Window Λ h w)
    (hl : m+1 ≤ n) (hq : 1+p.z₀-p.u ≤ q) (hN : (h:ℝ)^2*q ≤ n-(m+1:ℝ)) :
    cost Λ hl ≤ (n-(m+1):ℝ)^2 + ((h:ℝ)^2)^2*p.rho q + (h:ℝ)^2*p.beta q*y2 Λ hl := by
  let k := (n-(m+1):ℝ)^2 + ((h:ℝ)^2)^2*p.rho q
  have ht := edge_le (Λ := Λ) (f := fun ρ ν => (Exchange.B Λ hl ν ρ - (n-(m+1):ℝ))^2)
    (g := fun ρ ν => k + (h:ℝ)^2*p.beta q*y Λ hl ν ρ^2)
    (fun _ hp _ hρ => point_cost s a hw hl hp hρ hq hN)
  rw [edge_add,edge_const Λ hl,edge_mul] at ht
  exact ht

end OrdinaryLieb.Envelope.Profile
