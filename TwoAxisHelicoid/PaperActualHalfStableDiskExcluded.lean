import TwoAxisHelicoid.PaperHarmonicDiskPotentialsContinuous
import TwoAxisHelicoid.PaperFCSCanonicalDisk
import TwoAxisHelicoid.PaperFCSJacobiTestTransfer

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Topology Metric MeasureTheory Laplacian InnerProductSpace Manifold Bundle
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Topology ContDiff RealInnerProductSpace Manifold

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- A conformal minimal disk avoiding the origin and satisfying the
ordinary half-stability inequality cannot be complete in its physical
radially rescaled metric. The reciprocal conformal factor and both
potentials are computed from the immersion itself. -/
theorem harmonic_halfstable_disk_radial_metric_incomplete {X:ℂ→E3}
    (smooth:ContDiffOn ℝ ∞ X (cm1OpenDisk 1))
    (harm:∀ z∈cm1OpenDisk 1,HarmonicAt X z)
    (iso:∀ z∈cm1OpenDisk 1,⟪fderiv ℝ X z 1,fderiv ℝ X z I⟫=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖)
    (reg:∀ z∈cm1OpenDisk 1,Function.Injective (fderiv ℝ X z)) (away:∀ z∈cm1OpenDisk 1,X z≠0)
    {c:ℝ} (half:1/2≤c)
    (stable:∀ v:ℝ×ℝ→ℝ,ContDiff ℝ ∞ v → HasCompactSupport v →
      tsupport (scalarComplexLift v)⊆ball (0:ℂ) 1 →
      0≤planarQuadraticEnergy (fun p=>c*jacobiPotentialDensity (surfaceCartesianEquiv ∘ X) (planeComplex p)) v)
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) RiemannUnitDisk)
    (physical:∀ q:RiemannUnitDisk,∀ v:ℂ,Real.sqrt (g.inner q v v)=
      (‖X q‖/‖fderiv ℝ X q 1‖)⁻¹*‖v‖) : ¬DifferentialGeometry.RiemannianMetricComplete g := by
  intro complete
  let h:=fun w:ℂ=>‖X w‖/‖fderiv ℝ X w 1‖
  have ah (z:ℂ) (hz:z∈ball (0:ℂ) 1) : AnalyticAt ℝ h z ∧ 0<h z :=
    harmonic_disk_reciprocal_density_analytic (cm1OpenDisk 1).isOpen harm iso reg away hz
  obtain ⟨f,sf,cf,supp,neg⟩ := fcs_negative_test_on_canonical_disk g complete ah physical
  obtain ⟨cj,cl⟩ := harmonic_disk_radial_potentials_continuous smooth harm iso reg away
  have order (z:ℂ) (hz:z∈ball (0:ℂ) 1) :
      -(c*jacobiPotentialDensity (surfaceCartesianEquiv ∘ X) z)≤(Δ (fun w=>Real.log (h w))) z :=
    reciprocal_radius_disk_potential_dominates smooth harm iso reg away half ⟨z,hz⟩
  exact neg.not_ge (fcs_transfer_smaller_potential isOpen_ball (continuousOn_const.mul cj) cl order
    stable sf cf supp)

end TwoAxisHelicoid.Paper
