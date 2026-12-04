import TwoAxisHelicoid.PaperRegularLeafConormalData
import TwoAxisHelicoid.PaperPuncturedConormalDiskFilling
import TwoAxisHelicoid.PaperFilledLeafCountability
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped ContDiff Topology

theorem RemovableLeafChart.punctured_off_spatial_origin {D S : Set E3} (P : RemovableLeafChart D S)
    {c : ℂ} (cd : c ∈ P.domain) :
    ∀ᶠ w in 𝓝 c, w ≠ c → coordinateToEuclidean (P.X w) ∈ D \ {0} := by
  by_cases zero : coordinateToEuclidean (P.X c) = 0
  · filter_upwards [P.punctured_at cd,P.isOpen_domain.mem_nhds cd] with w leaf wd
    intro ne
    refine ⟨leaf ne,fun eq => ne ?_⟩
    have same : P.X w = P.X c := surfaceCartesianEquiv.symm.injective (eq.trans zero.symm)
    exact (P.left_inv w wd).symm.trans ((congrArg P.inv same).trans (P.left_inv c cd))
  · have extend := (coordinateToEuclidean.continuous.continuousAt.tendsto.comp (P.analyticAt cd).continuousAt.tendsto)
      (isClosed_singleton.isOpen_compl.mem_nhds zero)
    filter_upwards [P.punctured_at cd,extend] with w leaf nz using fun ne => ⟨leaf ne,nz⟩

/-- Each real removable disk of the original leaf carries a local smooth
filling of the same physical primitive and signed normal. -/
theorem RemovableLeafChart.physical_conormal_local_filling {D S : Set E3} (P : RemovableLeafChart D S)
    (R : PhysicalLeafConormalData (D \ {0})) {c : ℂ} (cd : c ∈ P.domain) :
    ∃ r > 0, ball c r ⊆ P.domain ∧ ∃ (v : ℂ → E3) (f : ℂ → RawSpatialCoordinates),
      ContinuousOn v (ball c r) ∧
      (∀ w ∈ ball c r, ‖v w‖ = 1 ∧ HasFDerivAt f
        ((-(rawCrossContinuous (surfaceCartesianEquiv (v w)))).comp (fderiv ℝ P.X w)) w) ∧
      (∀ w ∈ ball c r \ {c}, R.normal (coordinateToEuclidean (P.X w)) = v w ∧
        R.primitive (coordinateToEuclidean (P.X w)) = f w) := by
  have nb : ∀ᶠ w in 𝓝 c, w ∈ P.domain ∧ (w ≠ c → coordinateToEuclidean (P.X w) ∈ D \ {0}) :=
    Filter.Eventually.and (P.isOpen_domain.mem_nhds cd) (P.punctured_off_spatial_origin cd)
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp nb
  let B := ball c r
  let U := B \ {c}
  have within : B ⊆ P.domain := fun z hz => (sub hz).1
  have good (z : ℂ) (hz : z ∈ U) := (sub hz.1).2 hz.2
  let A := coordinateToEuclidean ∘ P.X
  have ca : ContinuousOn A U := coordinateToEuclidean.continuous.comp_continuousOn (fun z hz =>
    (P.analyticAt (within hz.1)).continuousAt.continuousWithinAt)
  have near (w : ℂ) (hw : w ∈ U) : ∀ᶠ z in 𝓝 w, coordinateToEuclidean (P.X z) ∈ D \ {0} :=
    Filter.eventually_of_mem ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hw) good
  refine ⟨r,rp,within,?_⟩
  exact extend_punctured_conjugate_over_regular_disk P.X (fun z hz => P.regular z (within hz))
    (R.normal ∘ A) (R.primitive ∘ A) (R.continuous_normal.comp ca good)
    (fun z hz => R.unit _ (good z hz)) (fun z hz => R.orthogonal P.X z _
      (P.analyticAt (within hz.1)).differentiableAt.hasFDerivAt (near z hz))
    (fun z hz => R.differential ℂ P.X z _ (P.analyticAt (within hz.1)).differentiableAt.hasFDerivAt (near z hz))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RemovableLeafChart.physical_conormal_local_filling

