import TwoAxisHelicoid.LocalDiffeomorphFiberSum

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Topology
open scoped Topology BigOperators

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [T2Space N]

private local instance : DecidableEq N := Classical.decEq N

theorem localDiffeomorphFiberSum_finite {F : M → N} (localF : IsLocalHomeomorph F)
    {h : M → ℝ} (compact : HasCompactSupport h) (y : N) :
    Function.HasFiniteSupport (fun x => if F x=y then h x else 0) := by
  classical
  apply (compact_local_homeomorph_fiber_finite localF compact y).subset
  intro x hx
  have equal : F x=y := by
    by_contra different
    simp [different] at hx
  have nonzero : h x≠0 := by simpa only [equal,ite_eq_left,mem_support] using hx
  exact ⟨subset_tsupport h nonzero,equal⟩

theorem localDiffeomorphFiberSum_add {F : M → N} (localF : IsLocalHomeomorph F)
    {h k : M → ℝ} (compactH : HasCompactSupport h) (compactK : HasCompactSupport k) (y : N) :
    localDiffeomorphFiberSum F (fun x => h x+k x) y=
      localDiffeomorphFiberSum F h y+localDiffeomorphFiberSum F k y := by
  classical
  unfold localDiffeomorphFiberSum
  have identity : (fun x => if F x=y then h x+k x else 0)=
      fun x => (if F x=y then h x else 0)+(if F x=y then k x else 0) := by
    funext x
    split_ifs <;> simp
  rw [identity]
  exact finsum_add_distrib (localDiffeomorphFiberSum_finite localF compactH y)
    (localDiffeomorphFiberSum_finite localF compactK y)

theorem localDiffeomorphFiberSum_sum {F : M → N} (localF : IsLocalHomeomorph F)
    {ι : Type*} (s : Finset ι) (h : ι → M → ℝ)
    (compact : ∀ i∈s,HasCompactSupport (h i)) (y : N) :
    localDiffeomorphFiberSum F (fun x => ∑ i∈s,h i x) y=
      ∑ i∈s,localDiffeomorphFiberSum F (h i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [localDiffeomorphFiberSum]
  | @insert i s off induction =>
    simp only [Finset.sum_insert off]
    have compactSum : HasCompactSupport (fun x => ∑ j∈s,h j x) := by
      have hs := HasCompactSupport.finset_sum fun j hj => compact j (Finset.mem_insert_of_mem hj)
      convert hs using 1
      funext x
      simp only [Finset.sum_apply]
    rw [localDiffeomorphFiberSum_add localF (compact i (Finset.mem_insert_self i s)) compactSum]
    rw [induction (fun j hj => compact j (Finset.mem_insert_of_mem hj))]

omit [TopologicalSpace M] [TopologicalSpace N] [T2Space N] in
theorem localDiffeomorphFiberSum_mul_base (F : M → N) (h : M → ℝ) (v : N → ℝ) (y : N) :
    localDiffeomorphFiberSum F (fun x => v (F x)*h x) y=
      v y*localDiffeomorphFiberSum F h y := by
  classical
  unfold localDiffeomorphFiberSum
  have identity : (fun x => if F x=y then v (F x)*h x else 0)=
      fun x => v y*(if F x=y then h x else 0) := by
    funext x
    split_ifs with equal
    · rw [equal]
    · simp
  rw [identity,mul_finsum]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.localDiffeomorphFiberSum_sum
#print axioms TwoAxisHelicoid.localDiffeomorphFiberSum_mul_base
