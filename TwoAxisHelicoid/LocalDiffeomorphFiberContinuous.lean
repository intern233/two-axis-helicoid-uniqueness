import TwoAxisHelicoid.LocalDiffeomorphFiberSum

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff BigOperators

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace ℂ M] [ChartedSpace ℂ N]

/-- The actual compact fiber sum is continuous, even when the local
isometry has infinitely many global sheets or is not proper. -/
theorem localDiffeomorphFiberSum_continuous [T2Space M] [T2Space N]
    {F : M → N} (localF : IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F)
    {h : M → ℝ} (continuous : Continuous h) (compact : HasCompactSupport h) :
    Continuous (localDiffeomorphFiberSum F h) := by
  classical
  rw [continuous_iff_continuousAt]
  intro y
  obtain ⟨s,Φ,V,openV,point,target,same,disjoint,cover⟩ :=
    compact_local_diffeomorph_inverse_branches localF compact y
  have branch (i : M) (hi : i∈s) : ContinuousAt (fun z => h ((Φ i).symm z)) y :=
    continuous.continuousAt.comp ((Φ i).contMDiffOn_invFun.continuousOn.continuousAt
      ((Φ i).open_target.mem_nhds (target i hi point)))
  have sumContinuous : ContinuousAt (fun z => ∑ i∈s,h ((Φ i).symm z)) y := by
    clear target disjoint cover same
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (continuousAt_const (y := (0:ℝ)))
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (branch i (Finset.mem_insert_self i s)).add
        (ih (fun j hj => branch j (Finset.mem_insert_of_mem hj)))
  apply sumContinuous.congr_of_eventuallyEq
  filter_upwards [openV.mem_nhds point] with z hz
  exact localDiffeomorphFiberSum_eq_branches s Φ (fun i hi => target i hi hz) same disjoint
    (fun x nonzero equal => cover x (subset_tsupport h nonzero) (equal ▸ hz))

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.localDiffeomorphFiberSum_continuous
