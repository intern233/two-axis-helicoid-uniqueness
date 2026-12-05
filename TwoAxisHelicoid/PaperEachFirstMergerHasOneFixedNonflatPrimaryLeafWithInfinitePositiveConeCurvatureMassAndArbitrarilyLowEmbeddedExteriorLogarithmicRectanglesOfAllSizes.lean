import TwoAxisHelicoid.PaperInEveryFirstMergerOneFixedNonflatGenuinePrimaryLeafHasInfiniteIntrinsicGaussianCurvatureMassInEveryPositiveConeTruncationAtTheTrueUnitContactWithoutAnyUpperPlane
import TwoAxisHelicoid.PaperOneActualPositiveGapLeafAccumulatingAtANonzeroCentralSingularityContainsArbitrarilyLowClosedEmbeddedFiniteLogarithmicStripsAtEverySufficientlyLargeExactStartingRadius
set_option maxHeartbeats 950000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Manifold Bundle MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Actual compactly tested curvature mass of one fixed primary leaf
above the contact is infinite in each truncated positive cone. -/
theorem every_first_merger_has_one_fixed_actual_primary_leaf_with_infinite_cone_curvature_mass_and_arbitrarily_low_embedded_exterior_logarithmic_rectangles_of_all_sizes :
    ∃A>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3},IsFlatBlowdownPlane D.atlas m 0 → ∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν →
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
    ∃y:E3,∃yr:y∈D.L\D.P,(¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n)) ∧ (∀z∈D.atlas.leaf y,0< inner ℝ z n) ∧
      (∀(P:E3→L[ℝ]ℂ),(∀v,‖P v‖≤‖v‖) → (∀v,‖v‖≤‖P v‖+|inner ℝ v n|) →
        ∀{W V:ℝ},∀wp:0≤W,∀vp:1≤V,∃B>0,∀R>B,∀η>0,∃v∈D.atlas.leaf y,‖P v‖=R ∧
          ∃F:C(Icc (0:ℝ) W×Icc (0:ℝ) V,E3),Topology.IsClosedEmbedding F ∧
            F (⟨0,le_rfl,wp⟩,⟨0,le_rfl,zero_le_one.trans vp⟩)=v ∧
            ∀z,F z∈D.atlas.leaf y ∧ P (F z)=(Real.exp z.1.val:ℂ)*orientationRay (z.2.val:OrientationCircle)*P v ∧ inner ℝ (F z) n∈Ioo (0:ℝ) η) ∧
      letI:=D.atlas.intrinsicLeafTopology yr
      letI:=D.atlas.intrinsicLeafChartedSpace yr
      letI:=D.atlas.intrinsicLeaf_isManifold yr
      letI:=D.atlas.intrinsicLeaf_hausdorff yr
      letI:=(D.atlas.intrinsicLeaf_countability yr).1
      letI:MeasurableSpace (IntrinsicBlowdownLeaf D.atlas y):=borel _
      letI:BorelSpace (IntrinsicBlowdownLeaf D.atlas y):=⟨rfl⟩
      let g:=D.atlas.intrinsicLeafInducedMetric yr
      ∀R>0,∀M:ℝ,∃K:Set (IntrinsicBlowdownLeaf D.atlas y),IsCompact K ∧
        (∀q∈K,dist q.position w<R ∧ dist q.position w≤ A*inner ℝ q.position n) ∧
        M<∫q in K,-2*surfaceGaussianCurvature g q ∂riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=IntrinsicBlowdownLeaf D.atlas y) g := by
  classical
  obtain ⟨A,ap,all⟩:=in_every_first_merger_one_fixed_genuine_nonflat_primary_leaf_has_infinite_intrinsic_gaussian_curvature_mass_in_every_truncation_of_one_positive_cone_at_the_same_singular_contact
  refine ⟨A,ap,?_⟩
  intro s core a D m flat ν normal
  obtain ⟨n,sg,cn,w,ws,wh,wu,y,yr,nonflat,positive,mass⟩:=all D flat normal
  refine ⟨n,sg,cn,w,ws,wh,wu,y,yr,nonflat,positive,?_,mass⟩
  intro P pn split W V wp vp
  have nz:w≠0:=by rintro rfl;rw [norm_zero] at wu;norm_num at wu
  let L:=IntrinsicBlowdownLeaf D.atlas y
  let _:=D.atlas.intrinsicLeafTopology yr
  let _:=D.atlas.intrinsicLeafChartedSpace yr
  let _:=D.atlas.intrinsicLeaf_isManifold yr
  let _:=D.atlas.intrinsicLeaf_hausdorff yr
  let _:=(D.atlas.intrinsicLeaf_countability yr).1
  let _ :MeasurableSpace L:=borel _
  let _ :BorelSpace L:=⟨rfl⟩
  apply any_fixed_positive_primary_leaf_approaching_a_nonzero_central_singularity_contains_arbitrarily_low_embedded_logarithmic_rectangles_of_every_prescribed_size_at_all_large_exact_radii D ws nz wh cn normal P pn split yr (positive y (D.atlas.mem_leaf_self _)) _ wp vp
  intro h hp
  obtain ⟨K,_,inside,growth⟩:=mass (min 1 h) (lt_min zero_lt_one hp) 0
  obtain ⟨q,qk⟩:=Set.nonempty_iff_ne_empty.mpr (show K≠∅ by rintro rfl;simp at growth)
  have near:= (inside q qk).1
  have vertical:inner ℝ q.position n≤dist q.position w:=by
    simpa only [inner_sub_left,wh,sub_zero,cn.1,mul_one,dist_eq_norm] using real_inner_le_norm (q.position-w) n
  exact ⟨q.position,q.mem_leaf,near.trans_le (min_le_left _ _),positive _ q.mem_leaf,vertical.trans_lt (near.trans_le (min_le_right _ _))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_first_merger_has_one_fixed_actual_primary_leaf_with_infinite_cone_curvature_mass_and_arbitrarily_low_embedded_exterior_logarithmic_rectangles_of_all_sizes
