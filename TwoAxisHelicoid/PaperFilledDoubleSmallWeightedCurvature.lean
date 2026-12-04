import TwoAxisHelicoid.PaperFilledDoubleWideBallSmallCurvature
import TwoAxisHelicoid.PaperInverseRadiusEighthBall
noncomputable section
set_option maxHeartbeats 1200000
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric MeasureTheory Manifold Bundle InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A coarse inverse-radius bound on an entire punctured physical piece
improves to arbitrary smallness of curvature times radius at the center
of a sufficiently wide compact logarithmic-radius ball. -/
theorem filled_double_weighted_curvature_of_wide_uniformly_bounded_piece {K e:ℝ} (largeK:8≤K) (ep:0<e) :
    ∃ R:ℝ,1≤R ∧ ∀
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
      (∀ p v w,k.inner p v w=(‖X p‖^2)⁻¹*g.inner p v w) →
    (∀ z:V,‖X z‖*surfaceCurvatureScale (@RemovableLeafPoint.cartesian (A.leaf x) S) (i z)≤K) →
    ∀ q:V,IsCompact {w|riemannianEDistOf k q w≤ENNReal.ofReal R} →
      ‖X q‖*surfaceCurvatureScale (@RemovableLeafPoint.cartesian (A.leaf x) S) (i q)<e := by
  have kp:0<K:=by linarith
  obtain ⟨R,Rp,small⟩:=filled_double_small_scaled_curvature_of_wide_radial_ball (div_pos ep kp)
  refine ⟨R,Rp,?_⟩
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
  intro away k scaled weak q compact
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
  have normg(z:V)(v:TangentSpace 𝓘(ℝ,ℂ) z):g.inner z v v=‖mvfderiv 𝓘(ℝ,ℂ) X z v‖^2:=by
    rw [←real_inner_self_eq_norm_sq]
    exact actual z v v
  let Y:=@RemovableLeafPoint.cartesian (A.leaf x) S
  let W:V→Fin 3→ℝ:=Y ∘ i
  obtain ⟨ysm,yiso,_,_⟩:=A.filled_leaf_minimal_data finer regular reg
  have spec(u):HarmonicImmersionChart Y (chartAt ℂ u):=(A.removableLeaf_chart_geometry finer regular reg _ (chart_mem_atlas ℂ u)).2
  obtain ⟨_,_,_,_,transfer⟩:=open_part_preserves_physical_minimal_geometry Y ysm spec (A.removableLeafInducedMetric finer regular reg) yiso V
  let f:=K/‖X q‖
  have nr:0<‖X q‖:=norm_pos_iff.mpr (away q)
  have fp:0<f:=div_pos kp nr
  have unit:f*‖X q‖=K:=div_mul_cancel₀ K nr.ne'
  have allBound(z:V):‖X z‖*surfaceCurvatureScale W z≤K:=by rw [transfer];exact weak z
  have lip:=physical_position_nonexpanding_for_ordinary_metric g X sX normg
  have bounded:=inverse_radius_bound_controls_physical_eighth_ball g X lip (surfaceCurvatureScale W)
    (surfaceCurvatureScale_nonnegative W) K allBound q (away q)
  have lt:=small hN hu hn A finer regular hits outside reg p dbl o V pc away k scaled q f fp (by rw [unit];exact largeK) bounded compact
  change surfaceCurvatureScale W q / f < e/K at lt
  rw [transfer] at lt
  replace lt:=(lt_div_iff₀ kp).mp lt
  rw [show surfaceCurvatureScale Y (i q)/f*K=‖X q‖*surfaceCurvatureScale Y (i q) by dsimp [f];field_simp] at lt
  exact lt
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.filled_double_weighted_curvature_of_wide_uniformly_bounded_piece
