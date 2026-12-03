import TwoAxisHelicoid.PaperIntrinsicLogRadiusInChart
import TwoAxisHelicoid.PaperRawNormalWithHarmonicAreaCharts
import TwoAxisHelicoid.PaperRawPositiveRadialTiltDensity
import TwoAxisHelicoid.PaperDoubleNormalSheetOrientationIndependence

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Manifold Complex Matrix
open scoped Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Operator

/-- On the raw surface, the identity for the physical Laplace--Beltrami
operator holds for either geometric choice of unit normal, including at X=0. -/
theorem PaperSurface.original_log_radius_laplacian (s:PaperSurface) (N:s.carrier→E3)
    (unit:∀ p,‖N p‖=1) (orth:∀ p v,inner ℝ
      (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) v)) (N p)=0)
    (p:s.carrier):
    ΔG (I:=𝓘(ℝ,ℂ)) s.physicalInducedMetric ⟨s.physicalLogRadius,s.physical_log_radius_smooth⟩ p=
      4*regularizedPhysicalRadialTilt (coordinateToEuclidean (s.position p)) (N p) := by
  obtain ⟨M,_,mu,mo,charts⟩:=s.raw_normal_with_physical_harmonic_parameters
  obtain ⟨q,z,src,center,geom,normal⟩:=charts p
  let T:=coordinateToEuclidean.comp (fderiv ℝ (s.position ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p))
  have inj:Injective T:=surfaceCartesianEquiv.symm.injective.comp ((s.regular_charts p _ ((chartAt ℂ p).map_source (mem_chart_source ℂ p))).2)
  have sign:N p=M p ∨ N p= -M p:=regular_plane_unit_normal_choices inj (mu p) (unit p) (mo p) (orth p)
  have h:=s.intrinsic_log_radius_in_harmonic_chart q geom src
  rw [center] at normal
  change ΔG (I:=𝓘(ℝ,ℂ)) s.physicalInducedMetric ⟨s.physicalLogRadius,s.physical_log_radius_smooth⟩ (q z) =
    4*(1+(harmonicChartNormal (s.position ∘ q) z ⬝ᵥ s.position (q z))^2)/(1+s.position (q z) ⬝ᵥ s.position (q z))^2 at h
  rw [center] at h
  rw [h]
  have val:inner ℝ (coordinateToEuclidean (s.position p)) (M p)=
      harmonicChartNormal (s.position ∘ q) z ⬝ᵥ s.position p:=by
    rw [normal,real_inner_comm,disk_cartesian_inner]
  have sq:(inner ℝ (coordinateToEuclidean (s.position p)) (N p))^2=
      (harmonicChartNormal (s.position ∘ q) z ⬝ᵥ s.position p)^2:=by
    rcases sign with e|e
    · rw [e,val]
    · rw [e,inner_neg_right,neg_sq,val]
  rw [regularizedPhysicalRadialTilt,sq,←real_inner_self_eq_norm_sq,disk_cartesian_inner]
  ring

end TwoAxisHelicoid.Paper
