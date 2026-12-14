module
public import OrdinaryLieb.ParameterLines

/-! From the width bounds of the tensor argument to a comparison for
every normalized return coefficient. No order list is required. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Envelope
open Young Profile
variable {n m h w : ℕ} {Λ : n.Partition} {p : Profile}

inductive Listed : Profile → Prop
  | one : Listed line1
  | two : Listed line2
  | three : Listed line3
  | four : Listed line4
  | five : Listed line5
  | six : Listed line6
  | seven : Listed line7
  | eight : Listed line8
  | nine : Listed line9
  | ten : Listed line10

theorem Listed.checked (l : Listed p) : Checked p := by
  cases l
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10

structure Region (h w : ℕ) : Prop where
  height : 13 ≤ h
  small : h ≤ 17 → w+36 ≤ 4*h
  mid : 18 ≤ h → h ≤ 21 → w ≤ 2*h
  next : 22 ≤ h → h ≤ 24 → w+42 ≤ 4*h
  large : 25 ≤ h → 37*w ≤ 100*h

def excess (n h : ℕ) := ((n:ℝ)-(h:ℝ)^2)/(h:ℝ)^2

theorem excess_size (hh : 0 < h) (n : ℕ) : (n:ℝ) = (1+excess n h)*(h:ℝ)^2 := by
  unfold excess
  field_simp
  ring

theorem excess_nonneg (a : Window Λ h w) : 0 ≤ excess n h :=
  div_nonneg (sub_nonneg.mpr (by exact_mod_cast a.size.1)) (sq_nonneg _)

theorem excess_upper (a : Window Λ h w) {t : ℝ} (ht : (w:ℝ)-h ≤ h*t) :
    excess n h ≤ t := by
  have hh : 0 < (h:ℝ) := Nat.cast_pos.mpr a.pos
  have hl : (n:ℝ) ≤ (h:ℝ)*w := by exact_mod_cast a.size.2
  exact (div_le_iff₀ (by positivity)).mpr
    (by linarith [mul_le_mul_of_nonneg_left ht hh.le])

theorem fits_all (a : Window Λ h w) (h₀ : p.h₀ ≤ h)
    (ht : (w:ℝ)-h ≤ (h:ℝ)*p.t) (h₁ : (w:ℝ)-1 ≤ p.C*h)
    (h₂ : (h:ℝ)-1 ≤ p.α*(p.C*h)) (hz : p.z₀ = 0) (hu : p.z₁ = p.t) :
    Fits p n h w (excess n h) :=
  ⟨h₀,ht,h₁,h₂,hz.symm ▸ excess_nonneg a,hu.symm ▸ excess_upper a ht,excess_size a.pos n⟩

theorem region_profile (a : Window Λ h w) (b : Region h w) :
    ∃ p : Profile, Listed p ∧ Fits p n h w (excess n h) := by
  have hl := b.height
  by_cases hs : h ≤ 17
  · have hw' := b.small hs
    have hw : (w:ℝ)+36 ≤ 4*h := by exact_mod_cast hw'
    interval_cases h
    · refine ⟨_,.one,fits_all a ?_ ?_ ?_ ?_ rfl rfl⟩ <;> norm_num [line1] at hw ⊢ <;> first | omega | linarith
    · refine ⟨_,.two,fits_all a ?_ ?_ ?_ ?_ rfl rfl⟩ <;> norm_num [line2] at hw ⊢ <;> first | omega | linarith
    · refine ⟨_,.three,fits_all a ?_ ?_ ?_ ?_ rfl rfl⟩ <;> norm_num [line3] at hw ⊢ <;> omega
    · refine ⟨_,.four,fits_all a ?_ ?_ ?_ ?_ rfl rfl⟩ <;> norm_num [line4] at hw ⊢ <;> omega
    · refine ⟨_,.five,fits_all a ?_ ?_ ?_ ?_ rfl rfl⟩ <;> norm_num [line5] at hw ⊢ <;> first | omega | linarith
  by_cases hm : h ≤ 21
  · have hw : (w:ℝ) ≤ 2*h := by exact_mod_cast b.mid (by omega) hm
    have hh : (18:ℝ) ≤ h := by exact_mod_cast (show 18 ≤ h by omega)
    have hh' : (h:ℝ) ≤ 21 := by exact_mod_cast hm
    refine ⟨_,.six,fits_all a ?_ ?_ ?_ ?_ rfl rfl⟩ <;> norm_num [line6] <;> linarith
  by_cases hn : h ≤ 24
  · have hw : (w:ℝ)+42 ≤ 4*h := by exact_mod_cast b.next (by omega) hn
    have hh : (22:ℝ) ≤ h := by exact_mod_cast (show 22 ≤ h by omega)
    have hh' : (h:ℝ) ≤ 24 := by exact_mod_cast hn
    refine ⟨_,.seven,fits_all a ?_ ?_ ?_ ?_ rfl rfl⟩ <;> norm_num [line7] <;> linarith
  have hw : (37:ℝ)*w ≤ 100*h := by exact_mod_cast b.large (by omega)
  have hh : (25:ℝ) ≤ h := by exact_mod_cast (show 25 ≤ h by omega)
  have ht : (w:ℝ)-h ≤ (h:ℝ)*1.703 := by linarith
  have he := excess_nonneg a
  have hg := excess_upper a ht
  rcases le_total (excess n h) 0.15 with hi | hi
  · refine ⟨_,.eight,?_⟩
    constructor <;> norm_num [line8] <;> first | exact excess_size a.pos n | linarith
  rcases le_total (excess n h) 0.35 with hj | hj
  · refine ⟨_,.nine,?_⟩
    constructor <;> norm_num [line9] <;> first | exact excess_size a.pos n | linarith
  refine ⟨_,.ten,?_⟩
  constructor <;> norm_num [line10] <;> first | exact excess_size a.pos n | linarith

theorem Listed.comparison (l : Listed p) {z : ℝ} (s : Fits p n h w z)
    (a : Window Λ h w) (hm : m ≤ n) :
    actual Λ m ≤ Real.exp 0.8*p.trial h n m ∧
    (2*m ≤ n+1 → actual Λ m ≤ p.trial h n m) :=
  Profile.comparison s l.checked.valid l.checked.trial a
    (l.checked.early _ s.start s.stop) (l.checked.late _ s.start s.stop) hm

theorem region_comparison (a : Window Λ h w) (b : Region h w) :
    ∃ p : Profile, Listed p ∧ Fits p n h w (excess n h) ∧ ∀ m, m ≤ n →
      actual Λ m ≤ Real.exp 0.8*p.trial h n m ∧
      (2*m ≤ n+1 → actual Λ m ≤ p.trial h n m) := by
  obtain ⟨p,l,s⟩ := region_profile a b
  exact ⟨p,l,s,fun _ hm => l.comparison s a hm⟩

end OrdinaryLieb.Envelope
