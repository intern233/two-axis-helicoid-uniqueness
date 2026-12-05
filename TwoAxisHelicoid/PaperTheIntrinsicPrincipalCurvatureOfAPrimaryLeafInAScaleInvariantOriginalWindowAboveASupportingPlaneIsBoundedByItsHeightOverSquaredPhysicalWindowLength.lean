import TwoAxisHelicoid.PaperAtAnyRegularGenuineLimitPointWithAProportionalOriginalCurvatureWindowOneFullSameLeafGaussDiskHasThePrescribedPhysicalScale
import TwoAxisHelicoid.PaperTheTrueCenterCurvatureOfAnyBoundedGaussDiskAboveAnArbitraryAffinePlaneIsControlledByItsHeightOverTheSquaredRadius
import TwoAxisHelicoid.PaperEverySpatiallyConvergingOriginalMaterialSequenceAtARegularFirstMergerPointHasExactCurvatureConvergenceToThePrincipalCurvatureOfItsTrueIntrinsicLeaf
set_option maxHeartbeats 1000000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle Complex
open scoped Topology RealInnerProductSpace ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem for_any_regular_primary_leaf_a_proportional_original_curvature_window_and_a_true_supporting_affine_plane_bound_its_actual_principal_curvature_by_height_over_squared_window_length
    {s:PaperSurface}{core:s.carrier}{a:ℕ → ℝ}(D:FirstMergerRawBlowdown s core a)
    {η:ℝ}(ep:0<η)(B:ℝ):∃C>0,∀x:E3,∀xr:x∈D.L\D.P,∀ρ>0,
      (∀ᶠ i in (D.l:Filter ℕ),∀p:s.carrier,dist (a i • coordinateToEuclidean (s.position p)) x<η*ρ  → 
        ρ*surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)  → 
      ∀n:E3,‖n‖=1  →  ∀b:ℝ,(∀v∈D.atlas.leaf x,b< inner ℝ n v)  → 
        letI:=D.atlas.intrinsicLeafTopology xr
        letI:=D.atlas.intrinsicLeafChartedSpace xr
        ρ^2*surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian D.atlas (x:=x)) ⟨x,D.atlas.mem_leaf_self x⟩
          ≤ C*(inner ℝ n x-b) := by
  obtain ⟨d,k,dp,ds,kp,patch⟩:=a_proportional_window_of_true_original_material_curvature_gives_a_genuine_same_leaf_normalized_gauss_disk_with_physical_scale_one_fixed_multiple_of_the_window_length s D.finer D.atlas D.singular D.hits D.outside η B ep
  refine ⟨3072/(k^2*d^2),by positivity,?_⟩
  intro x xr ρ rp bound n unit b above
  let A:=D.atlas
  let _:=A.intrinsicLeafTopology xr
  let _:=A.intrinsicLeafChartedSpace xr
  let _:=A.intrinsicLeaf_isManifold xr
  let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
  let p:IntrinsicBlowdownLeaf A x:=⟨x,A.mem_leaf_self x⟩
  let β:=k*ρ
  have bp:0<β:=mul_pos kp rp
  obtain ⟨Q,g,leaf,an,gb,dg⟩:=patch x xr ρ rp bound
  let U:=ball (0:ℂ) d
  have op:IsOpen U:=isOpen_ball
  have z0:(0:ℂ)∈U:=mem_ball_self dp
  have inc:U⊆ball (0:ℂ) (1/4096):=ball_subset_ball ds.le
  obtain ⟨F,spec⟩:=A.harmonic_disk_smooth_intrinsic_lift D.finer D.regular xr Q.position op
    (fun z hz=>⟨fun j=>(Q.harmonic z (inc hz)).comp_CLM (ContinuousLinearMap.proj j),Q.conformal z (inc hz),Q.regular z (inc hz)⟩)
    (fun z hz=>leaf z (ball_subset_closedBall hz))
  have cf:ContinuousOn F U:=fun z hz=>(spec z hz).1.continuousAt.continuousWithinAt
  let X:=fun w=>β⁻¹ • Q.position w
  have dx(z:ℂ)(hz:z∈U):HasFDerivAt X (nullRealDerivative (finiteGaussTriple (g z) 1)) z:=by
    have out:=(dg z hz).const_smul β⁻¹
    change HasFDerivAt X (β⁻¹ • (β • nullRealDerivative (finiteGaussTriple (g z) 1))) z at out
    rwa [smul_smul,inv_mul_cancel₀ bp.ne',one_smul] at out
  have law(z:ℂ)(hz:z∈U):HasFDerivAt (fun w=>β⁻¹ • (Y (F w)-0)) (nullRealDerivative (finiteGaussTriple (g z) 1)) z:=by
    apply (dx z hz).congr_of_eventuallyEq
    filter_upwards [op.mem_nhds hz] with v hv
    rw [sub_zero,(show Y (F v)=Q.position v from (spec v hv).2)]
  obtain ⟨_,_,regular,minimal⟩:=A.intrinsicLeaf_minimal_data xr
  have rate:=normalized_gauss_chart_physical_curvature regular minimal (inv_pos.mpr bp) (0:Fin 3 → ℝ) op cf an law z0
  have center:F 0=p:=IntrinsicBlowdownLeaf.ext (by
    have val:=congrArg coordinateToEuclidean (spec 0 z0).2
    change coordinateToEuclidean (surfaceCartesianEquiv (F 0).position)=coordinateToEuclidean (Q.position 0) at val
    rw [surfaceEuclidean_toCartesian,Q.center] at val
    exact val)
  have pos:0<1+normSq (g 0):=by linarith only [normSq_nonneg (g 0)]
  have eq:chartCurvatureScale X 0=surfaceCurvatureScale Y p*β:=by
    rw [local_actual_finite_gauss_curvature op an dx z0]
    rw [center,div_inv_eq_mul] at rate
    exact (div_eq_iff (pow_ne_zero 2 pos.ne')).mpr rate.symm
  have height(z:ℂ):inner ℝ n (coordinateToEuclidean (X z)) + (-(β⁻¹*b))=β⁻¹*(inner ℝ n (coordinateToEuclidean (Q.position z))-b):=by
    dsimp only [X];rw [map_smul,real_inner_smul_right];ring
  have est:=a_bounded_normalized_finite_gauss_disk_above_any_affine_plane_has_center_curvature_at_most_a_universal_constant_times_its_actual_height_over_the_squared_radius n unit (-(β⁻¹*b)) dp an gb dx (fun z hz=>by
    rw [height];exact mul_pos (inv_pos.mpr bp) (sub_pos.mpr (above _ (leaf z (ball_subset_closedBall hz)))))
  rw [height,Q.center,eq] at est
  change ρ^2*surfaceCurvatureScale Y p≤3072/(k^2*d^2)*(inner ℝ n x-b)
  have inv:β*β⁻¹=1:=mul_inv_cancel₀ bp.ne'
  have posden:0<k^2*d^2:=by positivity
  rw [div_mul_eq_mul_div,le_div_iff₀ posden]
  have scaled:=mul_le_mul_of_nonneg_left est bp.le
  have ht:β*(3072*(β⁻¹*(inner ℝ n x-b)))=3072*(inner ℝ n x-b):=by
    calc _=3072*(β*β⁻¹)*(inner ℝ n x-b):=by ring
         _=_:=by rw [inv,mul_one]
  rw [ht] at scaled
  dsimp only [β] at scaled
  nlinarith only [scaled]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.for_any_regular_primary_leaf_a_proportional_original_curvature_window_and_a_true_supporting_affine_plane_bound_its_actual_principal_curvature_by_height_over_squared_window_length
