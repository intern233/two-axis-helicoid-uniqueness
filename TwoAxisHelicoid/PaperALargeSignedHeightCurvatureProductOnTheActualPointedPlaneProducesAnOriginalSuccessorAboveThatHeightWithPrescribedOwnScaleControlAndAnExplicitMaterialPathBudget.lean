import TwoAxisHelicoid.PaperRadialSegmentsOfThePhysicalExponentialPlaneReachTheExactOriginalMarkWithLipschitzSpeedAtMostItsParameterNormAtEveryZoom
import TwoAxisHelicoid.PaperASingleTrueMaterialPointWithLargePositiveHeightTimesCurvatureGivesAShortlyAccessibleOriginalDoubleCurvatureBallOfAnyPrescribedOwnRadiusEntirelyAboveTheSameHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold
open DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

/-- A true positive height-curvature product on the embedded plane supplies an actual
original successor on this very sequence. The full requested intrinsic curvature
window at the successor stays above the specified height. The path budget from the
original center is explicit in the chosen limit parameter and its true curvature. -/
theorem CenteredOriginalPlaneCharts.a_positive_height_curvature_product_on_the_actual_pointed_plane_gives_a_short_original_successor_with_any_own_scale_intrinsic_control_paid_by_that_product
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{F:ℂ→E3}
    (A:CenteredOriginalPlaneCharts s q b l F)(bp:∀i,0<b i)(emb:IsEmbedding F)
    (lim:TendstoLocallyUniformly (fun i=>s.pointedPhysicalExponential (q i) (b i)) F (l:Filter ℕ)):
    let X:=coordinateToEuclidean ∘ s.position
    let Z:=fun i (w:s.carrier)=>b i • (X w-X (q i))
    let κ:=fun i=>surfaceCurvatureScale (fun w=>b i • s.position w)
    range F=materialSetTrace l (fun i=>range (Z i)) →
    (∀T>0,∀ᶠ i in (l:Filter ℕ),∀w:s.carrier,‖Z i w‖<T→κ i w≤2) →
    ∀(u:ℂ)(n:E3),‖n‖=1 →∀(H R:ℝ),0<R →
      let k:=chartCurvatureScale (A.disk u).position 0
      let h:=inner ℝ (F u) n
      0<k → 8*R<(h-H)*k →
      ∀ᶠ i in (l:Filter ℕ),∃w:s.carrier,k/2<κ i w ∧ H+(h-H)/4< inner ℝ (Z i w) n ∧
        HasShortPhysicalPath (Z i) (q i) w (2*max ‖u‖ (4*R/k)) ∧
        ∀y:s.carrier,HasShortPhysicalPath (Z i) w y (R/κ i w)→H< inner ℝ (Z i y) n ∧ κ i y≤2*κ i w:=by
  intro X Z κ trace cur u n unit H R rp k h kp large
  let v:=fun i=>framedExpMap s.physicalInducedMetric (q i) ((b i)⁻¹ • u)
  have cv:Tendsto (fun i=>Z i (v i)) (l:Filter ℕ) (𝓝 (F u)):=(lim.tendstoLocallyUniformlyOn (s:=(univ:Set ℂ))).tendsto_at (mem_univ u)
  have kc:=A.principal_curvature_of_every_approaching_original_material_sequence_converges_to_the_actual_curvature_of_the_same_pointed_plane bp emb trace cur u v cv
  have hc:Tendsto (fun i=>inner ℝ (Z i (v i)) n) (l:Filter ℕ) (𝓝 h):=cv.inner tendsto_const_nhds
  have product:Tendsto (fun i=>(inner ℝ (Z i (v i)) n-H)*κ i (v i)) (l:Filter ℕ) (𝓝 ((h-H)*k)):=(hc.sub_const H).mul kc
  have positive:H<h:=by
    by_contra! neg
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr neg) kp.le)) ((by positivity:0<8*R).trans large)
  filter_upwards [kc.eventually_const_lt (half_lt_self kp),hc.eventually_const_lt (show H+(h-H)/2<h by linarith),product.eventually_const_lt (show 4*R<(h-H)*k by linarith)] with i vr up room
  have vp:0<κ i (v i):=(half_pos kp).trans vr
  have embedded:IsClosedEmbedding (Z i):=((Homeomorph.smulOfNeZero (b i) (bp i).ne').isClosedEmbedding.comp ((Homeomorph.subRight (X (q i))).isClosedEmbedding.comp (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)))
  have cc:Continuous (κ i):=by
    have eq:κ i=fun p=>surfaceCurvatureScale s.position p/b i:=by
      funext p
      simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal (bp i) 0 p
    rw [eq];exact (surfaceCurvatureScale_continuous s.regular_charts s.minimal).div_const _
  obtain ⟨w,inc,step,high,ball⟩:=a_single_material_point_with_large_positive_height_curvature_product_gives_an_accessible_full_intrinsic_double_curvature_ball_above_that_height embedded cc (v i) rp unit vp room
  have cost:2*R/κ i (v i)≤4*R/k:=by
    apply (div_le_div_iff₀ vp kp).mpr
    nlinarith only [mul_le_mul_of_nonneg_left vr.le rp.le]
  have st:=each_radial_parameter_of_an_original_pointed_exponential_has_an_actual_material_path_with_speed_at_most_its_norm_in_the_same_zoom s (q i) (bp i) u
  exact ⟨w,vr.trans_le inc,by linarith only [high,up],(st.mono (le_max_left _ _)).trans_double (step.mono (cost.trans (le_max_right _ _))),ball⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalPlaneCharts.a_positive_height_curvature_product_on_the_actual_pointed_plane_gives_a_short_original_successor_with_any_own_scale_intrinsic_control_paid_by_that_product

