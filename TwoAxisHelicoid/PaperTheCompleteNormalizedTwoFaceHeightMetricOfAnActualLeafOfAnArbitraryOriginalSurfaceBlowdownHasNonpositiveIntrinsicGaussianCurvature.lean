import TwoAxisHelicoid.PaperWeightedCurvatureAtOpenChart
import TwoAxisHelicoid.PaperTheLogarithmicConformalFactorOfTheTwoFaceHeightMetricIsSubharmonicInEveryActualHarmonicChartAndItsIntrinsicGaussianCurvatureIsNonpositive
import TwoAxisHelicoid.PaperActualLeafCoverParameter
import TwoAxisHelicoid.PaperHalfspaceDiskCurvature
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology Matrix Laplacian InnerProductSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
variable {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L){x:E3}(regular:x∈L\S)

/-- On the actual reparametrized secondary leaf the complete two-face
conformal metric has nonpositive Gaussian curvature. -/
theorem BlowdownRegularAtlas.the_intrinsic_gaussian_curvature_of_the_normalized_two_face_height_metric_on_every_actual_open_slab_leaf_is_nonpositive (T:E3→L[ℝ]ℝ)
    (lo hi:ℝ)(inside:∀q:IntrinsicBlowdownLeaf A x,T q.position∈Ioo lo hi):
    letI:=A.intrinsicLeafTopology regular
    letI:=A.intrinsicLeafChartedSpace regular
    letI:=A.intrinsicLeaf_isManifold regular
    letI:=A.intrinsicLeaf_hausdorff regular
    ∀g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicBlowdownLeaf A x),
      (∀q v w,g.inner q v w=(((T q.position-lo)*(hi-T q.position)/(hi-lo))^2)⁻¹*(A.intrinsicLeafInducedMetric regular).inner q v w) →
      ∀q,surfaceGaussianCurvature g q≤0 := by
  let _ := A.intrinsicLeafTopology regular
  let _ := A.intrinsicLeafChartedSpace regular
  let _ := A.intrinsicLeaf_isManifold regular
  let _ := A.intrinsicLeaf_hausdorff regular
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  intro g form q
  let c:=Classical.choose (A.intrinsicLeaf_chart_at regular q)
  obtain ⟨r,rp,rs,src,center,target,position_eq⟩:= Classical.choose_spec (A.intrinsicLeaf_chart_at regular q)
  let P:=A.patches q.position (A.leaf_subset_regular regular q.mem_leaf)
  have cm:c∈IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ (IntrinsicBlowdownLeaf A x):=
    IsManifold.subset_maximalAtlas (chart_mem_atlas ℂ q)
  let Φ:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ (IntrinsicBlowdownLeaf A x) ∞:=
    {toPartialEquiv:=c.symm.toPartialEquiv,open_source:=c.open_target,open_target:=c.open_source,
     contMDiffOn_toFun:=contMDiffOn_symm_of_mem_maximalAtlas cm,contMDiffOn_invFun:=contMDiffOn_of_mem_maximalAtlas cm}
  have inc:(cm1OpenDisk r:Set ℂ)⊆Φ.source:=by intro z hz;change z∈c.target; rwa [target]
  have isoData (z:ℂ) (hz:z∈cm1OpenDisk r) : HarmonicAt (X ∘ Φ) z ∧
      (⟪fderiv ℝ (X ∘ Φ) z 1,fderiv ℝ (X ∘ Φ) z I⟫=0 ∧ ‖fderiv ℝ (X ∘ Φ) z 1‖=‖fderiv ℝ (X ∘ Φ) z I‖) ∧
      Function.Injective (fderiv ℝ (X ∘ Φ) z) := by
    have small:=ball_subset_ball rs hz
    have germ: (X ∘ Φ)=ᶠ[𝓝 z] coordinateToEuclidean ∘ P.position := by
      filter_upwards [(cm1OpenDisk r).isOpen.mem_nhds hz] with w hw
      exact position_eq w hw
    have hP:=(P.analytic z small).differentiableAt
    let D:=coordinateToEuclidean.comp (fderiv ℝ P.position z)
    have dEq:fderiv ℝ (X ∘ Φ) z=D:=germ.fderiv_eq.trans ((coordinateToEuclidean.hasFDerivAt.comp z hP.hasFDerivAt).fderiv)
    obtain ⟨equal,orth⟩ := (conformalCoordinateDerivatives_iff_dot hP).mp (P.conformal z small)
    have ds : ‖D 1‖^2=‖D I‖^2 := by
      rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,inner_eq_dot,inner_eq_dot]
      exact equal
    have os : ⟪D 1,D I⟫=0 := by rw [inner_eq_dot];exact orth
    refine ⟨(harmonicAt_congr_nhds germ).mpr ((P.harmonic z small).comp_CLM coordinateToEuclidean),?_⟩
    rw [dEq]
    exact ⟨⟨os,by nlinarith [norm_nonneg (D 1),norm_nonneg (D I)]⟩,surfaceCartesianEquiv.symm.injective.comp (P.regular z small)⟩
  let base:cm1OpenDisk r:=⟨0,mem_ball_self rp⟩
  have orig:Φ (base:ℂ)=q:=by change c.symm 0=q;rw [←center,c.left_inv src]
  rw [←orig]
  let H:=T ∘ X
  let W:=fun q=>Real.log (hi-lo)-Real.log (H q-lo)-Real.log (hi-H q)
  have sm:=(A.intrinsicLeaf_position_immersion regular).1
  have sh:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ H:=T.contDiff.contMDiff.comp sm
  have sw:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ W:=by
    intro p
    have l1:ContDiffAt ℝ ∞ Real.log (H p-lo):=Real.contDiffAt_log.mpr (sub_pos.mpr (inside p).1).ne'
    have l2:ContDiffAt ℝ ∞ Real.log (hi-H p):=Real.contDiffAt_log.mpr (sub_pos.mpr (inside p).2).ne'
    exact (contMDiffAt_const.sub (l1.contMDiffAt.comp p ((sh p).sub contMDiffAt_const))).sub
      (l2.contMDiffAt.comp p (contMDiffAt_const.sub (sh p)))
  apply weighted_curvature_at_physical_open_chart X sm W sw g _ Φ (cm1OpenDisk r) inc
    (fun z hz=>(isoData z hz).1) (fun z hz=>(isoData z hz).2.1) (fun z hz=>(isoData z hz).2.2) _ base
  · intro p v w
    rw [form]
    have ord:0<hi-lo:=sub_pos.mpr ((inside p).1.trans (inside p).2)
    have u:0<H p-lo:=sub_pos.mpr (inside p).1
    have d:0<hi-H p:=sub_pos.mpr (inside p).2
    change (((H p-lo)*(hi-H p)/(hi-lo))^2)⁻¹ * _ = Real.exp (2*(Real.log (hi-lo)-Real.log (H p-lo)-Real.log (hi-H p)))*_
    rw [two_mul,Real.exp_add,Real.exp_sub,Real.exp_sub,Real.exp_log ord,Real.exp_log u,Real.exp_log d]
    have scale:(((H p-lo)*(hi-H p)/(hi-lo))^2)⁻¹=((hi-lo)/(H p-lo)/(hi-H p))*((hi-lo)/(H p-lo)/(hi-H p)):=by field_simp
    rw [scale]
    rfl
  · intro z hz
    exact the_negative_logs_of_both_positive_face_distances_of_a_harmonic_height_have_nonnegative_total_laplacian ((isoData z hz).1.comp_CLM T) (inside (Φ z))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.the_intrinsic_gaussian_curvature_of_the_normalized_two_face_height_metric_on_every_actual_open_slab_leaf_is_nonpositive
