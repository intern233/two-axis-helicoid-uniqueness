import TwoAxisHelicoid.PaperEveryOriginalFirstMergerHasAnExactUnitVariationalMarkWithAStrongerIntrinsicallyConcentricCoreWhoseActualSelectedMultiturnSpiralsFlattenOntoItsTrueEquatorAtEveryFiniteRadiusInTheUnitMarksOwnScale
import TwoAxisHelicoid.PaperEveryVanishingSpatialCeilingOnAnExpandingOriginalIntrinsicDiskAtAMovingSecondaryConcentrationForcesUnboundedCompactMaterialCurvatureMassOutsideThatEntireDiskButJoinedToItsCenterInEverySmallSpatialBall
import TwoAxisHelicoid.PaperEveryActualFirstMergerHasExpandingOneSidedNormalDisksWhoseShrinkingConcentricMaterialDisksCarryBothDivergingCurvatureMassAndDivergingAreaInTheFixedCenterCurvatureUnits
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace Manifold Bundle
open MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
theorem one_and_the_same_exact_unit_first_merger_mark_has_concentric_and_intrinsically_escaping_unbounded_curvature_mass_and_a_stronger_concentric_core_whose_prescribed_original_spirals_flatten_with_uniform_true_travel_at_every_finite_own_radius :
    ∃W>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3},IsFlatBlowdownPlane D.atlas m 0→∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let κ:=fun i=>surfaceCurvatureScale (fun u=>a i • s.position u)
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
    ∃(p r:ℕ→s.carrier)(G d:ℕ→ℝ),
    let c:=fun i=>κ i (p i)
    let Z:=fun i (u:s.carrier)=>c i • (X i u-X i (p i))
    Tendsto (fun i=>X i (p i)) (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto c (D.l:Filter ℕ) atTop ∧
    (0:E3)∈ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) (fun i=>X i (p i)) (D.l:Filter ℕ) ∧
    Tendsto G (D.l:Filter ℕ) atTop ∧ Tendsto d (D.l:Filter ℕ) (𝓝 0) ∧
    Tendsto (fun i=>Z i (r i)) (D.l:Filter ℕ) (𝓝 0) ∧ Tendsto (fun i=>(c i)⁻¹*κ i (r i)) (D.l:Filter ℕ) atTop ∧
    (∀ᶠ i in (D.l:Filter ℕ),HasShortPhysicalPath (X i) (p i) (r i) (d i/c i)) ∧
    (∀ᶠ i in (D.l:Filter ℕ),IsNormalIntrinsicBall s.physicalInducedMetric (p i) ((G i/c i)/a i) ∧
      (∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (G i/c i)→inner ℝ (Z i u) n<(G i)⁻¹) ∧
      ∀u:s.carrier,riemannianEDistOf s.physicalInducedMetric (p i) u<ENNReal.ofReal ((G i/c i)/a i)→inner ℝ (Z i u) n<(G i)⁻¹) ∧
    (∀R>0,let V:=fun i=>{u:s.carrier|riemannianEDistOf s.physicalInducedMetric (p i) u<ENNReal.ofReal ((R/c i)/a i)}
      Tendsto (fun i=>∫z in V i,-2*surfaceGaussianCurvature s.physicalInducedMetric z ∂s.physicalRiemannianArea) (D.l:Filter ℕ) atTop ∧
      Tendsto (fun i=>s.physicalRiemannianArea.real (V i)/(((R/c i)/a i)^2)) (D.l:Filter ℕ) atTop ∧
      ∀H:ℝ,∀ᶠ i in (D.l:Filter ℕ),∃K:Set s.carrier,IsCompact K ∧
      (∀z∈K,JoinedIn ((Z i) ⁻¹' ball 0 R) (p i) z ∧ (G i)⁻¹ < inner ℝ (Z i z) n ∧
        ENNReal.ofReal ((G i/c i)/a i)≤riemannianEDistOf s.physicalInducedMetric (p i) z) ∧
      H≤∫z in K,-2*surfaceGaussianCurvature s.physicalInducedMetric z ∂s.physicalRiemannianArea) ∧
    ∀{M:ℕ},24≤M→∀slope>0,∃σ L C:ℝ,0<σ ∧ σ ≤ slope ∧ 0<L ∧ 1≤C ∧
    (∀ᶠ i in (D.l:Filter ℕ),Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (r i) (C/κ i (r i)) L M σ)) ∧
    ∀R>0,∃K>0,∀η>0,∀ᶠ i in (D.l:Filter ℕ),∀Q:OppositelyOrientedOriginalInterleavingSheets s ν (a i) (r i) (C/κ i (r i)) L M σ,
      let H:=Q.first
      let J:=Ioo (H.α+W) (H.α+2*Real.pi*(M:ℝ)-W)
      let mark:=fun θ:ℝ=>H.Ψ (⟨Real.log (R/c i),θ⟩:ℂ)
      (∀θ∈J,|inner ℝ (Z i (mark θ)) n|<η ∧ HasShortPhysicalPath (X i) (p i) (mark θ) (K/c i)) ∧
      ∀θ∈J,θ+2*Real.pi∈J→∀v:s.carrier,Z i v∈segment ℝ (Z i (mark θ)) (Z i (mark (θ+2*Real.pi)))→|inner ℝ (Z i v) n|<η:=by
  obtain ⟨W,wp,all⟩:=the_intrinsically_concentric_stronger_core_of_an_exact_unit_variational_mark_in_every_first_merger_has_its_own_selected_original_multiturn_spirals_flatten_onto_the_unit_marks_true_equator_at_every_finite_radius_with_bounded_material_travel_from_that_same_unit_mark
  refine ⟨W,wp,?_⟩
  intro s core a D m flat ν normal X κ
  obtain ⟨n,sg,fn,w,ws,wh,wu,p,r,G,d,ow,cg,hit,gg,dz,rz,high,path,disk,spirals⟩:=all D flat normal
  let c:=fun i=>κ i (p i)
  let Z:=fun i (u:s.carrier)=>c i • (X i u-X i (p i))
  have nz:w≠0:=norm_ne_zero_iff.mp (wu.trans_ne one_ne_zero)
  have az:=D.marks.shrinks.mono_left D.finer
  have IM:=higher_curvature_at_vanishing_normalized_true_path_length_forces_divergent_actual_gaussian_curvature_mass_in_every_fixed_normalized_intrinsic_ball_about_the_same_remote_material_mark s p r nz D.marks.positive az cg dz ow high path
  have IA:=much_higher_curvature_at_vanishing_normalized_true_path_length_forces_every_fixed_intrinsic_ball_about_the_same_remote_mark_to_have_divergent_actual_area_in_that_normalization s p r nz D.marks.positive az cg dz ow high path
  have outside:=a_vanishing_spatial_ceiling_on_an_expanding_original_intrinsic_disk_centered_at_a_genuine_moving_secondary_concentration_forces_unbounded_curvature_mass_outside_the_entire_disk_but_joined_to_its_center_in_every_small_spatial_ball D nz wh fn normal p c G cg gg ow hit (disk.mono (fun i win=>win.2.2))
  refine ⟨n,sg,fn,w,ws,wh,wu,p,r,G,d,ow,cg,hit,gg,dz,rz,high,path,disk,?_,spirals⟩
  exact fun R rp=>⟨IM R rp,IA R rp,outside R rp⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_and_the_same_exact_unit_first_merger_mark_has_concentric_and_intrinsically_escaping_unbounded_curvature_mass_and_a_stronger_concentric_core_whose_prescribed_original_spirals_flatten_with_uniform_true_travel_at_every_finite_own_radius
