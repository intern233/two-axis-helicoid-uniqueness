import TwoAxisHelicoid.PaperEveryIntrinsicSecondaryLeafOfAMovingOriginalZoomHasTheGenuineInducedAndRadiallyRescaledMetricsAndInteriorDiskBarriers
import TwoAxisHelicoid.PaperHalfspaceHeightMetric
import TwoAxisHelicoid.PaperActualLeafHeightGaussian
import TwoAxisHelicoid.PaperActualHalfspacePlaneCover
import TwoAxisHelicoid.PaperActualLeafCoverParameter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Manifold Bundle
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Metric

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem SecondaryBlowdownAtlas.intrinsicLeaf_height_metric {s:PaperSurface} {centers:ℕ→s.carrier} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:SecondaryBlowdownAtlas s centers a l S L) {x:E3} (regular:x∈L\S)
    (T:E3→L[ℝ]ℝ) (unit:‖T‖≤1) :
    letI := A.intrinsicLeafTopology regular
    letI := A.intrinsicLeafChartedSpace regular
    letI := A.intrinsicLeaf_isManifold regular
    letI := A.intrinsicLeaf_hausdorff regular
    letI := (A.intrinsicLeaf_countability regular).1
    ∀ g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicSecondaryLeaf A x), RiemannianMetricComplete g →
      (∀ q v w,g.inner q v w=(‖q.position‖^2)⁻¹*(A.intrinsicLeafInducedMetric regular).inner q v w) →
      (∀ q:IntrinsicSecondaryLeaf A x,0<T q.position) →
      ∃ k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicSecondaryLeaf A x), RiemannianMetricComplete k ∧
        ∀ q v w,k.inner q v w=((T q.position)^2)⁻¹*(A.intrinsicLeafInducedMetric regular).inner q v w := by
  let _ := A.intrinsicLeafTopology regular
  let _ := A.intrinsicLeafChartedSpace regular
  let _ := A.intrinsicLeaf_isManifold regular
  let _ := A.intrinsicLeaf_hausdorff regular
  let _ := (A.intrinsicLeaf_countability regular).1
  intro g complete form positive
  exact complete_height_metric_of_complete_radial_metric (A.intrinsicLeafInducedMetric regular) g complete
    (IntrinsicSecondaryLeaf.position (A:=A) (x:=x)) (A.intrinsicLeaf_position_immersion regular).1 form T unit positive

end TwoAxisHelicoid.Paper
end

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology Matrix Laplacian InnerProductSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

variable {s:PaperSurface} {centers:ℕ→s.carrier} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:SecondaryBlowdownAtlas s centers a l S L) {x:E3} (regular:x∈L\S)

/-- The physical height-rescaled metric of a genuine blowdown leaf has
nonpositive Gaussian curvature at every point. The actual atlas supplies
all centered disk, harmonicity, conformality and immersion data. -/
theorem SecondaryBlowdownAtlas.intrinsicLeaf_height_gaussian (T:E3→L[ℝ]ℝ)
    (positive:∀ q:IntrinsicSecondaryLeaf A x,0<T q.position) :
    letI := A.intrinsicLeafTopology regular
    letI := A.intrinsicLeafChartedSpace regular
    letI := A.intrinsicLeaf_isManifold regular
    letI := A.intrinsicLeaf_hausdorff regular
    ∀ g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicSecondaryLeaf A x),
      (∀ q v w,g.inner q v w=((T q.position)^2)⁻¹*(A.intrinsicLeafInducedMetric regular).inner q v w) →
      ∀ q,surfaceGaussianCurvature g q≤0 := by
  let _ := A.intrinsicLeafTopology regular
  let _ := A.intrinsicLeafChartedSpace regular
  let _ := A.intrinsicLeaf_isManifold regular
  let _ := A.intrinsicLeaf_hausdorff regular
  let X:=IntrinsicSecondaryLeaf.position (A:=A) (x:=x)
  intro g form q
  let c:=Classical.choose (A.intrinsicLeaf_chart_at regular q)
  obtain ⟨r,rp,rs,src,center,target,position_eq⟩:= Classical.choose_spec (A.intrinsicLeaf_chart_at regular q)
  let P:=A.patches q.position (A.leaf_subset_regular regular q.mem_leaf)
  have cm:c∈IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ (IntrinsicSecondaryLeaf A x):=
    IsManifold.subset_maximalAtlas (chart_mem_atlas ℂ q)
  let Φ:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ (IntrinsicSecondaryLeaf A x) ∞:=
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
  exact height_rescaled_curvature_at_physical_disk X (A.intrinsicLeaf_position_immersion regular).1 T positive g
    (fun y v w=>form y v w) Φ inc (fun z hz=>(isoData z hz).1) (fun z hz=>(isoData z hz).2.1)
      (fun z hz=>(isoData z hz).2.2) base

end TwoAxisHelicoid.Paper
end

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates DifferentialGeometry.Geometry.Riemannian.Exponential
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A genuine blowdown leaf lying in an open halfspace through the origin
has a covering from the ordinary plane by a smooth local diffeomorphism.
The radial metric's completeness is the only metric input. -/
theorem SecondaryBlowdownAtlas.intrinsicLeaf_open_halfspace_plane_cover
    {s:PaperSurface} {centers:ℕ→s.carrier} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:SecondaryBlowdownAtlas s centers a l S L) {x:E3} (reg:x∈L\S)
    (T:E3→L[ℝ]ℝ) (unit:‖T‖≤1) (positive:∀ q:IntrinsicSecondaryLeaf A x,0<T q.position) :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := A.intrinsicLeaf_isManifold reg
    letI := A.intrinsicLeaf_hausdorff reg
    letI := (A.intrinsicLeaf_countability reg).1
    ∀ g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicSecondaryLeaf A x), DifferentialGeometry.RiemannianMetricComplete g →
      (∀ q v w,g.inner q v w=(‖q.position‖^2)⁻¹*(A.intrinsicLeafInducedMetric reg).inner q v w) →
      ∃ F:ℂ→IntrinsicSecondaryLeaf A x,Function.Surjective F ∧ IsCoveringMap F ∧
        IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  let _ := A.intrinsicLeaf_hausdorff reg
  let _ := (A.intrinsicLeaf_countability reg).1
  let _ := A.intrinsicLeaf_pathConnected reg
  intro g complete form
  obtain ⟨k,ck,coef⟩:=A.intrinsicLeaf_height_metric reg T unit g complete form positive
  have K:=A.intrinsicLeaf_height_gaussian reg T positive k coef
  let p:IntrinsicSecondaryLeaf A x:=⟨x,A.mem_leaf_self x⟩
  let F:=framedExpMap k p
  obtain ⟨cover,loc⟩:=complete_nonpositive_leaf_plane_cover k ck p (fun z=>intrinsic_leaf_sectional_nonpos_of_gaussian k z (K z))
  refine ⟨F,?_,cover,loc⟩
  intro q
  obtain ⟨γ⟩:=PathConnectedSpace.joined (F 0) q
  obtain ⟨η,lifts,_⟩:=cover.exists_path_lifts γ.toContinuousMap 0 γ.source
  exact ⟨η 1,(congrFun lifts 1).trans γ.target⟩

end TwoAxisHelicoid.Paper
end

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology Matrix InnerProductSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace

/-- The original smoothly covered leaf carries a global harmonic conformal
plane or disk coordinate on its real plane cover. No complex atlas is
postulated on the leaf or the cover. -/
theorem SecondaryBlowdownAtlas.real_plane_cover_harmonic_parameter
    {s:PaperSurface} {centers:ℕ→s.carrier} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:SecondaryBlowdownAtlas s centers a l S L) {x:E3} (reg:x∈L\S) :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := A.intrinsicLeaf_isManifold reg
    ∀ F:ℂ→IntrinsicSecondaryLeaf A x, IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F →
      ∃ c:OpenPartialHomeomorph ℂ ℂ,c.source=univ ∧ (c.target=univ ∨ c.target=ball (0:ℂ) 1) ∧
        c∈IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ ℂ ∧ HarmonicImmersionChart (IntrinsicSecondaryLeaf.cartesian A ∘ F) c := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  intro F loc
  let Y:=IntrinsicSecondaryLeaf.cartesian A (x:=x)
  let X:=IntrinsicSecondaryLeaf.position (A:=A) (x:=x)
  obtain ⟨sm,inj⟩:=A.intrinsicLeaf_position_immersion reg
  let C:=surfaceCartesianEquiv.toContinuousLinearMap
  have sy:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) ∞ Y:=C.contDiff.contMDiff.comp sm
  have iy (p:IntrinsicSecondaryLeaf A x):Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) Y p):=by
    change Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) (C ∘ X) p)
    rw [mfderiv_comp p ((C.contDiff (n:=∞)).contMDiff.mdifferentiableAt (by simp)) ((sm p).mdifferentiableAt (by simp)),mfderiv_eq_fderiv,C.fderiv]
    exact surfaceCartesianEquiv.injective.comp (inj p)
  have sc:=sy.comp loc.contMDiff
  have ic (z:ℂ) : Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) (Y ∘ F) z) := by
    rw [mfderiv_comp z ((sy (F z)).mdifferentiableAt (by simp)) (loc.contMDiff.mdifferentiableAt (by simp))]
    have fi:= (loc.mfderivToContinuousLinearEquiv (by simp) z).injective
    exact (iy (F z)).comp fi
  have hr (p:IntrinsicSecondaryLeaf A x):RegularImmersionChart Y (chartAt ℂ p):=
    (A.intrinsicLeaf_chart_geometry reg _ (chart_mem_atlas ℂ p)).1
  have zero (p:IntrinsicSecondaryLeaf A x):coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0:=by
    let d:=Classical.choose (A.intrinsicLeaf_chart_at reg p)
    obtain ⟨r,rp,rs,_,center,_,eq⟩:=Classical.choose_spec (A.intrinsicLeaf_chart_at reg p)
    let P:=A.patches p.position (A.leaf_subset_regular reg p.mem_leaf)
    have germ:(Y ∘ d.symm)=ᶠ[𝓝 0] P.position:=by
      filter_upwards [ball_mem_nhds (0:ℂ) rp] with w hw
      exact congrArg WithLp.ofLp (eq w hw)
    have within:=ball_subset_ball rs (mem_ball_self (x:=(0:ℂ)) rp)
    have met := (conformalCoordinateDerivatives_iff_dot (P.analytic 0 within).differentiableAt).mp (P.conformal 0 within)
    change coordinateMeanCurvature (Y ∘ d.symm) (d p)=0
    rw [center,coordinateMeanCurvature_congr germ]
    exact conformal_harmonic_coordinate_mean_curvature_zero (P.harmonic 0 within) rfl met.1.symm met.2
  have hzero (z:ℂ):coordinateMeanCurvature ((Y ∘ F) ∘ (chartAt ℂ z).symm) (chartAt ℂ z z)=0:=by
    change coordinateMeanCurvature (Y ∘ F) z=0
    exact continuous_minimal_surface_parameter hr zero loc.contMDiff.continuous.continuousAt ((sc z).contDiffAt)
  have pos:PositiveSurfaceAtlas ℂ:=by
    intro z w _
    change 0<planeRealJacobian (fderiv ℝ id z)
    simp [planeRealJacobian]
  exact full_harmonic_parameter_of_minimal_topological_plane sc ic pos hzero ⟨Homeomorph.refl _⟩

end TwoAxisHelicoid.Paper
end

#print axioms TwoAxisHelicoid.Paper.SecondaryBlowdownAtlas.intrinsicLeaf_open_halfspace_plane_cover
#print axioms TwoAxisHelicoid.Paper.SecondaryBlowdownAtlas.real_plane_cover_harmonic_parameter
