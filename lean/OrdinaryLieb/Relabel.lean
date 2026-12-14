module
public import OrdinaryLieb.MonotoneField

/-! The conditional experiment of exposing any one of the unused labels. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
variable {m n : ℕ}

def Fixes (m : ℕ) (g : SG n) := ∀ i, (i : Fin n).val < m → g i = i

theorem Fixes.mul {g k : SG n} (hg : Fixes m g) (hk : Fixes m k) : Fixes m (g*k) :=
  fun i hi => by rw [Perm.mul_apply,hk i hi,hg i hi]

theorem Fixes.swap {i j : Fin n} (hi : m ≤ i.val) (hj : m ≤ j.val) :
    Fixes m (Equiv.swap i j) :=
  fun _ hk => swap_apply_of_ne_of_ne (by rintro rfl; omega) (by rintro rfl; omega)

theorem Fixes.out {g : SG n} (hg : Fixes m g) {i : Fin n} (hi : m ≤ i.val) :
    m ≤ (g i).val := by
  by_contra! h
  have e := g.injective (hg _ h)
  rw [e] at h
  omega

theorem Fixes.comm {g : SG n} (hg : Fixes m g) (h : m ≤ n) (x : A m) :
    Commute (incl h x) (U g) := by
  induction x using MonoidAlgebra.induction_on with
  | of a =>
    change incl h (U a) * U g = U g * incl h (U a)
    rw [incl_U,← map_mul,← map_mul]
    congr 1
    apply Equiv.ext
    intro i
    rw [Perm.mul_apply,Perm.mul_apply]
    by_cases hi : i.val < m
    · rw [hg i hi,hg _ (extend_lt h a hi)]
    · rw [extend_out _ _ (hg.out (not_lt.mp hi)),extend_out _ _ (not_lt.mp hi)]
  | add _ _ hx hy => rw [map_add]; exact hx.add_left hy
  | smul _ _ hx => rw [map_smul]; exact hx.smul_left _

theorem Fixes.next {g : SG n} (hg : Fixes m g) (h : m+1 ≤ n)
    (hf : g (marked h) = marked h) : Fixes (m+1) g := by
  intro i hi
  by_cases he : i.val < m
  · exact hg _ he
  have e : i = marked h := Fin.ext (by rw [val_marked]; omega)
  rw [e,hf]

def moved (h : m+1 ≤ n) (x : A (m+1)) (i : Fin n) :=
  U (swap (marked h) i) * incl h x * U (swap (marked h) i)

@[simp] theorem moved_base (h : m+1 ≤ n) (x : A (m+1)) : moved h x (marked h) = incl h x := by
  rw [moved,show swap (marked h) (marked h) = (1 : SG n) from swap_self _,map_one,mul_one,one_mul]

theorem moved_dag (h : m+1 ≤ n) (x : A (m+1)) (i : Fin n) :
    dag (moved h x i) = moved h (dag x) i := by
  rw [moved,moved,dag_mul,dag_mul,dag_U,swap_inv,dag_incl,mul_assoc]

theorem moved_cov (h : m+1 ≤ n) (x : A (m+1)) {g : SG n}
    (hg : Fixes m g) {i : Fin n} (hi : m ≤ i.val) :
    U g * moved h x i = moved h x (g i) * U g := by
  let a := swap (marked h) i
  let b := swap (marked h) (g i)
  have he : Fixes (m+1) (b*g*a) := by
    have ha : Fixes m a := Fixes.swap le_rfl hi
    have hb : Fixes m b := Fixes.swap le_rfl (hg.out hi)
    apply ((hb.mul hg).mul ha).next h
    simp [a,b]
  have he' := (he.comm h x).symm.eq
  have hb : U b * U b = 1 := by rw [← map_mul]; simp only [b,swap_mul_self,map_one]
  have ha : U a * U a = 1 := by rw [← map_mul]; simp only [a,swap_mul_self,map_one]
  rw [map_mul U _ a, map_mul U b g] at he'
  have t := congrArg (fun z => U b * z * U a) he'
  simp only [mul_assoc, ← mul_assoc (U b) (U b), hb, ha,
    one_mul,mul_one] at t
  change U g * (U a * incl h x * U a) = U b * incl h x * U b * U g
  simp only [mul_assoc]
  exact t

def aggregate (h : m+1 ≤ n) (x : A (m+1)) :=
  ∑ i ∈ unseen (prev h), moved h x i

theorem aggregate_comm (h : m+1 ≤ n) (x : A (m+1)) {g : SG n}
    (hg : Fixes m g) : Commute (aggregate h x) (U g) := by
  symm
  change U g * (∑ i ∈ unseen (prev h), moved h x i) =
    (∑ i ∈ unseen (prev h), moved h x i) * U g
  rw [sum_mul,mul_sum]
  refine sum_bij (fun i _ => g i) ?_ (fun _ _ _ _ e => g.injective e) ?_ ?_
  · intro i hi
    exact (mem_unseen _ _).mpr (hg.out ((mem_unseen _ _).mp hi))
  · intro j hj
    obtain ⟨i,rfl⟩ := g.surjective j
    refine ⟨i,(mem_unseen _ _).mpr ?_,rfl⟩
    by_contra! hi
    rw [hg _ hi] at hj
    exact not_lt.mpr ((mem_unseen _ _).mp hj) hi
  · intro i hi
    exact moved_cov h x hg ((mem_unseen _ _).mp hi)

end OrdinaryLieb.Exchange
