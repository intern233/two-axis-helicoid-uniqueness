import TwoAxisHelicoid.PaperFilledOpenPointedConformalCollars
import TwoAxisHelicoid.PaperUniformLocalRadialCollarObstruction
import TwoAxisHelicoid.PaperFilledDoubleHarmonicDiskStability
noncomputable section
set_option maxHeartbeats 1200000
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric MeasureTheory Manifold Bundle InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A uniform isothermal curvature core on an actual double leaf forces
noncompactness of one finite radial ball on its open physical component.
Both the pointed harmonic disk cover and its stability follow from the
original blowdown geometry. -/
theorem curved_patch_forces_noncompact_radial_ball_on_filled_double_leaf
    {r m b C:ℝ} (rp:0<r) (mp:0 < m) (bp:0 < b) (cn:0≤C) (D:ℝ) :
    ∃ R:ℝ,0<R ∧ D<R ∧ ∀
    {s : PaperSurface} {N : s.carrier → E3}
    (_hN_cont : Continuous N) (_hN_unit : ∀ q, ‖N q‖ = 1)
    (_hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (_hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (_outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x:E3} (reg:x∈L \ S) (p:IntrinsicBlowdownLeaf A x) (_double:HasDoubleNormalSheets s N a l S L p.position)
    (o:E3),
    letI:=(A.removableLeafChartCore hfiner regular reg).toTopologicalSpace
    letI:=(A.removableLeafChartCore hfiner regular reg).toChartedSpace
    letI:=A.removableLeaf_isManifold hfiner regular reg
    letI:=A.removableLeaf_hausdorff hfiner regular reg
    ∀ (V:TopologicalSpace.Opens (RemovableLeafPoint (A.leaf x) S)),IsPreconnected (V:Set (RemovableLeafPoint (A.leaf x) S)) →
    let i:V→RemovableLeafPoint (A.leaf x) S:=Subtype.val
    let loc:=isLocalDiffeomorph_subtype_val (I:=𝓘(ℝ,ℂ)) V
    let X:V→E3:=fun p=>(i p).position-o
    let g:=localPullMetric (A.removableLeafInducedMetric hfiner regular reg) i loc
    (∀ p,X p≠0) → ∀ (k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) V),
      (∀ p v w,k.inner p v w=(‖X p‖^2)⁻¹*g.inner p v w) → ∀
    (c:ℂ→V) (_cc:ContinuousOn c (ball 0 r)) (_ic:InjOn c (ball 0 r))
    (Y:ℂ→E3) (_chart:∀ z∈ball (0:ℂ) r,X (c z)=Y z)
    (_sy:ContDiffOn ℝ ∞ Y (ball 0 r))
    (_iy:∀ z∈ball (0:ℂ) r,⟪fderiv ℝ Y z 1,fderiv ℝ Y z I⟫=0 ∧ ‖fderiv ℝ Y z 1‖=‖fderiv ℝ Y z I‖)
    (_ry:∀ z∈ball (0:ℂ) r,Injective (fderiv ℝ Y z))
    (_shape:∀ z∈ball (0:ℂ) r,m≤ -2*surfaceGaussianCurvature g (c z)*‖fderiv ℝ Y z 1‖^2 ∧
      b≤ -surfaceGaussianCurvature g (c z)*‖X (c z)‖^2)
    (_speedBound:∀ z∈ball (0:ℂ) r,∀ v:ℂ,‖fderiv ℝ Y z v‖≤C*‖Y z‖*‖v‖),
    (∀ z∈ball (0:ℂ) r,riemannianEDistOf k (c 0) (c z)≤ENNReal.ofReal D) →
    ¬IsCompact {w|riemannianEDistOf k (c 0) w≤ENNReal.ofReal (2*R+1)} := by
  obtain ⟨R,Rp,wide,obstruct⟩:=uniform_curved_chart_excludes_local_radial_collars rp mp bp cn D
  refine ⟨R,Rp,wide,?_⟩
  intro s N hN hu hn a l S L A finer regular hits outside x reg p dbl o
  let _:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
  let _:=(A.removableLeafChartCore finer regular reg).toChartedSpace
  let _:=A.removableLeaf_isManifold finer regular reg
  let _:=A.removableLeaf_hausdorff finer regular reg
  let _:=(A.removableLeaf_connected_countable finer regular reg).2.2
  intro V pc
  let _:PreconnectedSpace V:=Subtype.preconnectedSpace pc
  let _:LocallyCompactSpace V:=ChartedSpace.locallyCompactSpace ℂ V
  let _:SigmaCompactSpace V:=sigmaCompactSpace_of_locallyCompact_secondCountable
  let i:V→RemovableLeafPoint (A.leaf x) S:=Subtype.val
  let loc:=isLocalDiffeomorph_subtype_val (I:=𝓘(ℝ,ℂ)) V
  let P:=@RemovableLeafPoint.position (A.leaf x) S
  let X:V→E3:=fun p=>P (i p)-o
  let g:=localPullMetric (A.removableLeafInducedMetric finer regular reg) i loc
  try dsimp only
  intro away k scaled c cc ic Y chart sy iy ry shape speed core compact
  have sp:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ P:=(A.removableLeaf_position_immersion finer regular reg).1
  have sX:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X:=(sp.comp loc.contMDiff).sub contMDiff_const
  have actual (q:V) (v w:TangentSpace 𝓘(ℝ,ℂ) q):g.inner q v w=inner ℝ
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X q v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X q w):=by
    have der:mvfderiv 𝓘(ℝ,ℂ) X q=mvfderiv 𝓘(ℝ,ℂ) (P ∘ i) q:=by
      change mvfderiv 𝓘(ℝ,ℂ) ((P ∘ i)-(fun _=>o)) q=_
      rw [mvfderiv_sub (((sp.comp loc.contMDiff) q).mdifferentiableAt (by simp)) mdifferentiableAt_const,mvfderiv_const,sub_zero]
    change g.inner q v w=inner ℝ (mvfderiv 𝓘(ℝ,ℂ) X q v) (mvfderiv 𝓘(ℝ,ℂ) X q w)
    rw [der,mvfderiv_comp q ((sp _).mdifferentiableAt (by simp)) ((loc.contMDiff _).mdifferentiableAt (by simp)),localPullMetric_inner]
    rfl
  obtain ⟨U,F,ld,inside,cover,cent,room,Z,eq,sz,harm,iso,inj⟩:=A.filled_open_compact_ball_pointed_conformal_cover finer regular reg o V pc k (c 0) R Rp compact
  have smBall:IsCompact {w|riemannianEDistOf k (c 0) w≤ENNReal.ofReal (2*R)}:=compact.of_isClosed_subset
    (intrinsic_surface_closed_ball_isClosed k (c 0) (by positivity :0≤2*R))
    (fun z hz=>hz.trans (ENNReal.ofReal_le_ofReal (by linarith :2*R≤2*R+1)))
  apply obstruct X sX away g k actual scaled c cc ic Y chart sy iy ry shape speed U F ld inside cover cent
    (fun z hz=>room ((core z hz).trans (ENNReal.ofReal_le_ofReal (by linarith :D≤2*R)))) smBall room Z eq sz harm iso inj
  exact A.actual_filled_double_supplies_harmonic_disk_stability hN hu hn finer regular hits outside reg p dbl o (i ∘ F)
    (isLocalDiffeomorph_comp loc ld) Z eq harm iso inj

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.curved_patch_forces_noncompact_radial_ball_on_filled_double_leaf
