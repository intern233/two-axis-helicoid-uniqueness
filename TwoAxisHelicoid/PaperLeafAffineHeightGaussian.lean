import TwoAxisHelicoid.PaperHalfspaceLocalPullback
import TwoAxisHelicoid.PaperHalfspaceHeightMetric
import TwoAxisHelicoid.PaperTranslatedHarmonicJacobi

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology Matrix Laplacian InnerProductSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

variable {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (regular:x∈L\S)

/-- The physical height-rescaled metric of a genuine blowdown leaf has
nonpositive Gaussian curvature at every point. The actual atlas supplies
all centered disk, harmonicity, conformality and immersion data. -/
theorem BlowdownRegularAtlas.intrinsicLeaf_affine_height_gaussian (T:E3→L[ℝ]ℝ) (o:E3)
    (positive:∀ q:IntrinsicBlowdownLeaf A x,0<T (q.position-o)) :
    letI := A.intrinsicLeafTopology regular
    letI := A.intrinsicLeafChartedSpace regular
    letI := A.intrinsicLeaf_isManifold regular
    letI := A.intrinsicLeaf_hausdorff regular
    ∀ g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicBlowdownLeaf A x),
      (∀ q v w,g.inner q v w=((T (q.position-o))^2)⁻¹*(A.intrinsicLeafInducedMetric regular).inner q v w) →
      ∀ q,surfaceGaussianCurvature g q≤0 := by
  let _ := A.intrinsicLeafTopology regular
  let _ := A.intrinsicLeafChartedSpace regular
  let _ := A.intrinsicLeaf_isManifold regular
  let _ := A.intrinsicLeaf_hausdorff regular
  let X:=fun p:IntrinsicBlowdownLeaf A x=>p.position-o
  obtain ⟨sx,actual⟩:=A.translated_position_induces_leaf_metric regular o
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
    have germ: (X ∘ Φ)=ᶠ[𝓝 z] fun w=>coordinateToEuclidean (P.position w)-o := by
      filter_upwards [(cm1OpenDisk r).isOpen.mem_nhds hz] with w hw
      exact congrArg (fun v:E3=>v-o) (position_eq w hw)
    have hP:=(P.analytic z small).differentiableAt
    let D:=coordinateToEuclidean.comp (fderiv ℝ P.position z)
    have dEq:fderiv ℝ (X ∘ Φ) z=D:=by
      rw [germ.fderiv_eq,fderiv_sub_const]
      exact (coordinateToEuclidean.hasFDerivAt.comp z hP.hasFDerivAt).fderiv
    obtain ⟨equal,orth⟩ := (conformalCoordinateDerivatives_iff_dot hP).mp (P.conformal z small)
    have ds : ‖D 1‖^2=‖D I‖^2 := by
      rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,inner_eq_dot,inner_eq_dot]
      exact equal
    have os : ⟪D 1,D I⟫=0 := by rw [inner_eq_dot];exact orth
    refine ⟨(harmonicAt_congr_nhds germ).mpr (((P.harmonic z small).comp_CLM coordinateToEuclidean).sub (harmonicAt_const o)),?_⟩
    rw [dEq]
    exact ⟨⟨os,by nlinarith [norm_nonneg (D 1),norm_nonneg (D I)]⟩,surfaceCartesianEquiv.symm.injective.comp (P.regular z small)⟩
  let base:cm1OpenDisk r:=⟨0,mem_ball_self rp⟩
  have orig:Φ (base:ℂ)=q:=by change c.symm 0=q;rw [←center,c.left_inv src]
  rw [←orig]
  exact height_rescaled_curvature_at_physical_disk X sx T positive g
    (fun y v w=>(form y v w).trans (congrArg (fun t:ℝ=>((T (X y))^2)⁻¹*t) (actual y v w))) Φ inc (fun z hz=>(isoData z hz).1) (fun z hz=>(isoData z hz).2.1)
      (fun z hz=>(isoData z hz).2.2) base

end TwoAxisHelicoid.Paper
