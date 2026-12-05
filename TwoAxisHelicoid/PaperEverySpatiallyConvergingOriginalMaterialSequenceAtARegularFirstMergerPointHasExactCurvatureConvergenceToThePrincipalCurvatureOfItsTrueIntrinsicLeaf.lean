import TwoAxisHelicoid.PaperAllConvergingOriginalMarksAtARegularPointShareTheExactCurvatureOfOnePhysicalLimitPlaque
import TwoAxisHelicoid.PaperHarmonicLeafDiskLift
import TwoAxisHelicoid.PaperActualCompleteStableLeafCurvature
import TwoAxisHelicoid.PaperFirstMergerBlowdownCarriesTrueNormalizedMarks
set_option maxHeartbeats 820000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle Complex
open scoped Topology RealInnerProductSpace ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem every_original_mark_sequence_converging_spatially_to_a_regular_primary_point_has_curvature_converging_to_the_actual_principal_curvature_of_its_intrinsic_leaf {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {x:E3}(xr:x∈D.L\D.P)(p:ℕ→s.carrier)(xp:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (p i))) (D.l:Filter ℕ) (𝓝 x)):
    letI:=D.atlas.intrinsicLeafTopology xr
    letI:=D.atlas.intrinsicLeafChartedSpace xr
    Tendsto (fun i=>surfaceCurvatureScale (fun q=>a i • s.position q) (p i)) (D.l:Filter ℕ)
      (𝓝 (surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian D.atlas (x:=x)) ⟨x,D.atlas.mem_leaf_self x⟩)) := by
  let A:=D.atlas
  let _:=A.intrinsicLeafTopology xr
  let _:=A.intrinsicLeafChartedSpace xr
  let _:=A.intrinsicLeaf_isManifold xr
  let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
  obtain ⟨V,nb,B,bounds⟩:=D.regular x xr.2
  obtain ⟨R,rp,sub⟩:=Metric.mem_nhds_iff.mp nb
  obtain ⟨Q,g,ag,principal,der⟩:=every_converging_original_mark_in_an_eventually_regular_window_has_exact_curvature_convergence_in_a_genuine_plaque_on_the_same_ultrafilter s D.l D.finer a D.marks.positive p xp R rp sub B (D.finer bounds) D.outside
  let μ:=max 1 (max B (4/R))
  have mp:0<μ:=zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨r,rad,small,_,leaf⟩:=A.leaf_contains_patch_nbhd xr (A.mem_leaf_self x) Q
  let U:=ball (0:ℂ) r
  have ou:IsOpen U:=isOpen_ball
  have z0:(0:ℂ)∈U:=mem_ball_self rad
  have inc:U⊆ball (0:ℂ) (1/4096):=ball_subset_ball small
  obtain ⟨F,spec⟩:=A.harmonic_disk_smooth_intrinsic_lift D.finer D.regular xr Q.position ou
    (fun z hz=>⟨fun j=>(Q.harmonic z (inc hz)).comp_CLM (ContinuousLinearMap.proj j),Q.conformal z (inc hz),Q.regular z (inc hz)⟩)
    (fun z hz=>(leaf z hz).1)
  have cf:ContinuousOn F U:=fun z hz=>(spec z hz).1.continuousAt.continuousWithinAt
  have law(z:ℂ)(hz:z∈U):HasFDerivAt (fun w=>μ • (Y (F w)-0)) (nullRealDerivative (finiteGaussTriple (g z) 1)) z:=by
    have eq:(fun w=>μ • (Y (F w)-0))=ᶠ[𝓝 z] (fun w=>μ • Q.position w):=by
      filter_upwards [ou.mem_nhds hz] with y hy
      rw [sub_zero,(show Y (F y)=Q.position y from (spec y hy).2)]
    have out:HasFDerivAt (fun w=>μ • Q.position w) (nullRealDerivative (finiteGaussTriple (g z) 1)) z:=by
      have jet:HasFDerivAt Q.position (μ⁻¹ • nullRealDerivative (finiteGaussTriple (g z) 1)) z:=der z (inc hz)
      have moved:=jet.const_smul μ
      rw [smul_smul,mul_inv_cancel₀ mp.ne',one_smul] at moved
      exact moved
    exact out.congr_of_eventuallyEq eq
  obtain ⟨_,_,regular,minimal⟩:=A.intrinsicLeaf_minimal_data xr
  have cur:=normalized_gauss_chart_physical_curvature regular minimal mp (0:Fin 3→ℝ) ou cf (ag.mono inc) law z0
  have zero:F 0=⟨x,A.mem_leaf_self x⟩:=IntrinsicBlowdownLeaf.ext (by
    have val:=congrArg coordinateToEuclidean (spec 0 z0).2
    change coordinateToEuclidean (surfaceCartesianEquiv (F 0).position)=coordinateToEuclidean (Q.position 0) at val
    rw [surfaceEuclidean_toCartesian,Q.center] at val
    exact val)
  have denom:0<(1+normSq (g 0))^2:=sq_pos_of_pos (by linarith only [normSq_nonneg (g 0)])
  rw [zero] at cur
  have link:4*‖deriv g 0‖/(1+normSq (g 0))^2=surfaceCurvatureScale Y ⟨x,A.mem_leaf_self x⟩/μ:=
    (div_eq_iff denom.ne').mpr cur.symm
  change Tendsto _ _ (𝓝 ((4*‖deriv g 0‖/(1+normSq (g 0))^2)*μ)) at principal
  rw [link,div_mul_cancel₀ _ mp.ne'] at principal
  apply principal.congr'
  filter_upwards with i
  have scale:=positive_surface_dilation_curvature s.regular_charts s.minimal (D.marks.positive i) (0:Fin 3→ℝ) (p i)
  simp only [sub_zero] at scale
  exact scale.symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_mark_sequence_converging_spatially_to_a_regular_primary_point_has_curvature_converging_to_the_actual_principal_curvature_of_its_intrinsic_leaf
