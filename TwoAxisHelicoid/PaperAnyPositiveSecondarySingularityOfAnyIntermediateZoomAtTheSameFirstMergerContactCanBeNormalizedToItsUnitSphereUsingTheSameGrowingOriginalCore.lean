import TwoAxisHelicoid.PaperEveryFirstMergerForcesAPositiveSecondaryUnitSingularityOrAnActualPuncturedBallLaminationWithQuadraticCurvatureControlAndOneFixedPositiveLeafOfUnboundedCurvatureAtThePuncture
import TwoAxisHelicoid.PaperActualCurvatureConcentrationsInAnyMovingSecondaryZoomFormAClosedSetAndEachAdmitsNormalizedConvergingOriginalCoresWithGrowingSelfControlledIntrinsicWindowsOnTheSameFilter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem any_positive_singularity_of_any_secondary_zoom_about_a_growing_core_at_the_same_primary_contact_normalizes_to_an_actual_positive_secondary_unit_sphere_singularity
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){w n:E3}
    (t:ℕ→ℝ)(pos:∀i,0<t i)(zero:Tendsto t (D.l:Filter ℕ) (𝓝 0))(c:ℕ→s.carrier):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let o:=fun i=>X i (c i)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → Tendsto (fun i=>t i*κ i (c i)) (D.l:Filter ℕ) atTop →
    ∀z∈ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ),0< inner ℝ z n →
      HasPositiveUnitSecondarySingularity D w n:=by
  intro X o κ ow coreGrow z hit high
  have zp:0<‖z‖:=norm_pos_iff.mpr (fun e=>by rw [e,inner_zero_left] at high;exact high.false)
  let r:=‖z‖
  let T:=fun i=>r*t i
  have Tp:∀i,0<T i:=fun i=>mul_pos zp (pos i)
  have Tz:Tendsto T (D.l:Filter ℕ) (𝓝 0):=by simpa only [mul_zero] using zero.const_mul r
  obtain ⟨v,vl,vg,_⟩:=every_true_curvature_concentration_of_a_moving_secondary_zoom_is_realized_on_the_same_filter_by_actual_cores_with_growing_original_intrinsic_control s core D.finer D.marks.positive (Eventually.of_forall pos) hit
  have cg:Tendsto (fun i=>T i*κ i (c i)) (D.l:Filter ℕ) atTop:=by simpa only [T,mul_assoc] using coreGrow.const_mul_atTop zp
  have grow:Tendsto (fun i=>T i*κ i (v i)) (D.l:Filter ℕ) atTop:=by simpa only [T,mul_assoc] using vg.const_mul_atTop zp
  have newlim:Tendsto (fun i=>(T i)⁻¹ • (X i (v i)-o i)) (D.l:Filter ℕ) (𝓝 (r⁻¹ • z)):=by
    have vlim:Tendsto (fun i=>(t i)⁻¹ • (X i (v i)-o i)) (D.l:Filter ℕ) (𝓝 z):=vl
    simpa only [T,mul_inv_rev,smul_smul,mul_comm] using vlim.const_smul r⁻¹
  have unit:‖r⁻¹ • z‖=1:=by rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr zp).le];exact inv_mul_cancel₀ zp.ne'
  have hi:0< inner ℝ (r⁻¹ • z) n:=by rw [real_inner_smul_left];exact mul_pos (inv_pos.mpr zp) high
  refine ⟨T,Tp,Tz,c,v,r⁻¹ • z,ow,cg,newlim,grow,unit,hi,?_⟩
  intro ε ep M
  filter_upwards [Metric.tendsto_nhds.mp newlim ε ep,grow.eventually_gt_atTop M] with i near hot
  exact ⟨v i,near,hot⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_positive_singularity_of_any_secondary_zoom_about_a_growing_core_at_the_same_primary_contact_normalizes_to_an_actual_positive_secondary_unit_sphere_singularity
