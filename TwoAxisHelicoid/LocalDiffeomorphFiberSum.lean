import TwoAxisHelicoid.CompactLocalDiffeomorphBranches
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Topology.Algebra.Support

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff BigOperators

def localDiffeomorphFiberSum {M N : Type*} (F : M → N) (h : M → ℝ) (y : N) : ℝ := by
  classical
  exact ∑ᶠ x,if F x=y then h x else 0

theorem localDiffeomorphFiberSum_nonnegative {M N : Type*} (F : M → N) {h : M → ℝ}
    (nonnegative : ∀ x,0≤h x) (y : N) : 0≤localDiffeomorphFiberSum F h y := by
  classical
  apply finsum_nonneg
  intro x
  split_ifs <;> simp_all

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace ℂ M] [ChartedSpace ℂ N]

/-- Disjoint inverse branches compute the actual fiber sum. Points on
branches outside the support contribute zero and introduce no extra
multiplicity. -/
theorem localDiffeomorphFiberSum_eq_branches {F : M → N} {h : M → ℝ}
    (s : Finset M) (Φ : M → PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) M N ∞) {y : N}
    (target : ∀ i∈s,y∈(Φ i).target)
    (same : ∀ i,EqOn F (Φ i) (Φ i).source)
    (disjoint : (s : Set M).PairwiseDisjoint (fun i => (Φ i).source))
    (cover : ∀ x,h x≠0 → F x=y → ∃ i∈s,x∈(Φ i).source) :
    localDiffeomorphFiberSum F h y=∑ i∈s,h ((Φ i).symm y) := by
  classical
  let q : M → M := fun i => (Φ i).symm y
  have inside (i : M) (hi : i∈s) : q i∈(Φ i).source := (Φ i).map_target (target i hi)
  have value (i : M) (hi : i∈s) : F (q i)=y :=
    (same i (inside i hi)).trans ((Φ i).right_inv (target i hi))
  have injective : InjOn q (s : Set M) := by
    intro i hi j hj equal
    by_contra different
    exact Set.disjoint_left.mp (disjoint hi hj different) (inside i hi)
      (equal.symm ▸ inside j hj)
  have support : Function.support (fun x => if F x=y then h x else 0)⊆s.image q := by
    intro x hx
    have equal : F x=y := by
      by_contra different
      simp [different] at hx
    have nonzero : h x≠0 := by simpa only [equal,ite_eq_left,mem_support] using hx
    obtain ⟨i,hi,member⟩ := cover x nonzero equal
    apply Finset.mem_image.mpr
    refine ⟨i,hi,?_⟩
    exact (congrArg (Φ i).symm ((same i member).symm.trans equal)).symm.trans
      ((Φ i).left_inv member)
  change (∑ᶠ x,if F x=y then h x else 0)=_
  rw [finsum_eq_sum_of_support_subset _ support,Finset.sum_image injective]
  apply Finset.sum_congr rfl
  intro i hi
  exact ite_eq_left (value i hi)

omit [TopologicalSpace N] [ChartedSpace ℂ M] [ChartedSpace ℂ N] in
theorem localDiffeomorphFiberSum_support {F : M → N} {h : M → ℝ} :
    Function.support (localDiffeomorphFiberSum F h) ⊆ F '' tsupport h := by
  classical
  intro y hy
  by_contra off
  apply hy
  apply finsum_eq_zero_of_forall_eq_zero
  intro x
  split_ifs with equal
  · by_contra nonzero
    exact off ⟨x,subset_tsupport h nonzero,equal⟩
  · rfl

omit [ChartedSpace ℂ M] [ChartedSpace ℂ N] in
theorem localDiffeomorphFiberSum_compact [T2Space N] {F : M → N} {h : M → ℝ}
    (continuous : Continuous F) (compact : HasCompactSupport h) :
    HasCompactSupport (localDiffeomorphFiberSum F h) := by
  apply (compact.image continuous).of_isClosed_subset isClosed_closure
  exact closure_minimal localDiffeomorphFiberSum_support (compact.image continuous).isClosed

/-- Compactly supported smooth data may be summed over all fibers of
an arbitrary local diffeomorphism. Compactness supplies the finite local
branch representation, and hence smoothness, without a covering or
properness assumption. -/
theorem localDiffeomorphFiberSum_smooth [T2Space M] [T2Space N]
    {F : M → N} (localF : IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F)
    {h : M → ℝ} (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ h)
    (compact : HasCompactSupport h) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (localDiffeomorphFiberSum F h) := by
  intro y
  obtain ⟨s,Φ,V,openV,point,target,same,disjoint,cover⟩ :=
    compact_local_diffeomorph_inverse_branches localF compact y
  have sumSmooth : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞
      (fun z => ∑ i∈s,h ((Φ i).symm z)) y :=
    contMDiffAt_finsetSum fun i hi => (smooth _).comp y
      ((Φ i).contMDiffOn_invFun.contMDiffAt ((Φ i).open_target.mem_nhds (target i hi point)))
  apply sumSmooth.congr_of_eventuallyEq
  filter_upwards [openV.mem_nhds point] with z hz
  exact localDiffeomorphFiberSum_eq_branches s Φ (fun i hi => target i hi hz) same disjoint
    (fun x nonzero equal => cover x (subset_tsupport h nonzero) (equal ▸ hz))

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.localDiffeomorphFiberSum_smooth
#print axioms TwoAxisHelicoid.localDiffeomorphFiberSum_compact
