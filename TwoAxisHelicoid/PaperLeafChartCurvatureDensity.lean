import TwoAxisHelicoid.PaperCoverPhysicalInducedMetric
import TwoAxisHelicoid.PaperActualCompleteStableLeafCurvature
import TwoAxisHelicoid.PaperCoverGaussian
import TwoAxisHelicoid.PaperHalfspaceParameterGeometry
import TwoAxisHelicoid.ConformalChartIntrinsicStability
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.LocalDiffeomorph.Open

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology Matrix InnerProductSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
private local instance (U:TopologicalSpace.Opens ℂ):LocallyCompactSpace U:=U.isOpen.locallyCompactSpace
private local instance (U:TopologicalSpace.Opens ℂ):SigmaCompactSpace U:=by infer_instance

/-- The Jacobi density in any genuine leaf chart is its squared conformal speed times twice the squared physical curvature scale at the corresponding point. The chart can have any admissible center. -/
theorem BlowdownRegularAtlas.chart_jacobi_density_eq_intrinsic_curvature
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L \ S) :
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
    ∀ e∈atlas ℂ (IntrinsicBlowdownLeaf A x),∀ z∈e.target,
      jacobiPotentialDensity (Y ∘ e.symm) z=
        2*(surfaceCurvatureScale Y (e.symm z))^2*‖fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) z 1‖^2 := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  let g:=A.intrinsicLeafInducedMetric reg
  try dsimp only
  intro e member z hz
  let U:TopologicalSpace.Opens ℂ:=⟨e.target,e.open_target⟩
  let W:=Y ∘ e.symm
  let Z:=coordinateToEuclidean ∘ W
  let F:=fun y:U=>e.symm y
  have mem:e∈IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ (IntrinsicBlowdownLeaf A x):=IsManifold.subset_maximalAtlas member
  let Φ:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ (IntrinsicBlowdownLeaf A x) ∞:=
    {toPartialEquiv:=e.symm.toPartialEquiv,open_source:=e.open_target,open_target:=e.open_source,
     contMDiffOn_toFun:=contMDiffOn_symm_of_mem_maximalAtlas mem,contMDiffOn_invFun:=contMDiffOn_of_mem_maximalAtlas mem}
  have loc:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F:=
    isLocalDiffeomorph_restrict_open (f:=(Φ:ℂ→IntrinsicBlowdownLeaf A x)) U
      (fun y=>Φ.isLocalDiffeomorphAt _ _ _ y.property)
  have spec:=(A.intrinsicLeaf_chart_geometry reg e member).2
  have geom (w:ℂ) (hw:w∈U):HarmonicAt Z w ∧
      (⟪fderiv ℝ Z w 1,fderiv ℝ Z w I⟫=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖) ∧ Injective (fderiv ℝ Z w):=
    physical_geometry_of_harmonic_immersion_chart e spec hw
  have zs:ContDiffOn ℝ ∞ Z U:=fun w hw=>(coordinateToEuclidean.contDiff.contDiffAt.comp w
    (contDiffAt_pi.mpr fun j=>(_root_.HarmonicAt.analyticAt ((spec w hw).1 j)).contDiffAt)).contDiffWithinAt
  have zr (w:ℂ) (hw:w∈U):Injective (fderiv ℝ Z w):=(geom w hw).2.2
  let u:U:=⟨z,hz⟩
  have met:=covering_open_physical_induced_metric U X (A.intrinsicLeaf_position_immersion reg).1 g
    (fun _ _ _=>rfl) F loc Z (fun q=>(surfaceEuclidean_toCartesian _).symm) zs zr
  have gauss:surfaceGaussianCurvature (euclideanChartMetric U Z zs zr) u=surfaceGaussianCurvature g (F u):=by
    rw [←met,local_pullback_gaussian_curvature]
  have jac:=(conformal_chart_gaussian_density U zs (fun w hw=>(geom w hw).1) (fun w hw=>(geom w hw).2.1) zr u).2
  have same:surfaceCartesianEquiv ∘ Z=W:=funext fun w=>surfaceCartesian_toEuclidean (W w)
  rw [same,gauss] at jac
  obtain ⟨sm,im,rg,mn⟩:=A.intrinsicLeaf_minimal_data reg
  have k:=minimal_nonpos_curv_scale_sq g sm im rg mn (F u)
  change jacobiPotentialDensity W u=2*(surfaceCurvatureScale Y (F u))^2*‖fderiv ℝ Z u 1‖^2
  rw [k,←jac]
  ring

end TwoAxisHelicoid.Paper
