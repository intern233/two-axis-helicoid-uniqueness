import TwoAxisHelicoid.PaperFilledDoubleLocalCurvedCollarExclusion
import TwoAxisHelicoid.PaperPhysicalCurvedDiskFromCompactBall
import TwoAxisHelicoid.PaperOpenPhysicalCurvatureTransport
import TwoAxisHelicoid.PaperPhysicalChartRadialDistance
import TwoAxisHelicoid.PaperPhysicalQuarterBallFromRadialUnitBall
import TwoAxisHelicoid.PaperPhysicalPositionIntrinsicBound
noncomputable section
set_option maxHeartbeats 1200000
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric MeasureTheory Manifold Bundle InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- On every open piece of an actual filled double leaf, an arbitrarily wide
compact radial neighborhood forces the center curvature to be small in a
bounded-curvature normalization. The requisite Gauss chart, the positive
curvature core, the ordinary compact ball, the conformal cover and its
stability are all derived from the stated local geometry. -/
theorem filled_double_small_scaled_curvature_of_wide_radial_ball {e:ℝ} (ep:0<e) :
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
    let W:V→Fin 3→ℝ:=fun p=>(i p).cartesian
    let g:=localPullMetric (A.removableLeafInducedMetric hfiner regular reg) i loc
    (∀ p,X p≠0) → ∀ (k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) V),
      (∀ p v w,k.inner p v w=(‖X p‖^2)⁻¹*g.inner p v w) → ∀
    (q:V) (f:ℝ),0<f → 8≤f*‖X q‖ →
      (∀ z,riemannianEDistOf g q z≤ENNReal.ofReal (‖X q‖/8) → surfaceCurvatureScale W z≤2*f) →
      IsCompact {w|riemannianEDistOf k q w≤ENNReal.ofReal R} →
      surfaceCurvatureScale W q/f<e := by
  obtain ⟨r,m,b,rp,mp,bp,chart⟩:=physical_curved_chart_on_compact_bounded_curvature_ball ep
  obtain ⟨T,tp,_,obstruct⟩:=curved_patch_forces_noncompact_radial_ball_on_filled_double_leaf rp mp bp (by norm_num : (0:ℝ)≤38) (38*r)
  refine ⟨2*T+1,by linarith,?_⟩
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
  intro away k scaled q f fp large bounded compact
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
  have rk(z:V)(v:TangentSpace 𝓘(ℝ,ℂ) z):k.inner z v v=(‖X z‖^2)⁻¹*‖mvfderiv 𝓘(ℝ,ℂ) X z v‖^2:=by rw [scaled,normg]
  have unit:IsCompact {w|riemannianEDistOf k q w≤ENNReal.ofReal 1}:=compact.of_isClosed_subset
    (intrinsic_surface_closed_ball_isClosed k q zero_le_one) (fun _ h=>h.trans (ENNReal.ofReal_le_ofReal (by linarith:1≤2*T+1)))
  have rawball:=induced_closed_quarter_ball_compact_of_single_radial_ball g k X
    (physical_position_nonexpanding_for_ordinary_metric g X sX normg) scaled q (away q) unit
  let Y:=@RemovableLeafPoint.cartesian (A.leaf x) S
  let W:V→Fin 3→ℝ:=Y ∘ i
  obtain ⟨ysm,yiso,_,_⟩:=A.filled_leaf_minimal_data finer regular reg
  have spec(u):HarmonicImmersionChart Y (chartAt ℂ u):=(A.removableLeaf_chart_geometry finer regular reg _ (chart_mem_atlas ℂ u)).2
  obtain ⟨sw,met,rg,mn,_⟩:=open_part_preserves_physical_minimal_geometry Y ysm spec (A.removableLeafInducedMetric finer regular reg) yiso V
  have Xeq:(fun u:V=>coordinateToEuclidean (W u)-o)=X:=by
    funext u
    exact congrArg (fun v:E3=>v-o) (surfaceEuclidean_toCartesian (i u).position)
  have rphys:0<‖X q‖/8:=div_pos (norm_pos_iff.mpr (away q)) (by norm_num)
  have ball2:IsCompact {w|riemannianEDistOf g q w≤ENNReal.ofReal (2*(‖X q‖/8))}:=by
    simpa only [show 2*(‖X q‖/8)=‖X q‖/4 by ring] using rawball
  by_contra! positive
  have av:(1:ℝ)≤f*‖coordinateToEuclidean (W q)-o‖:=by rw [congrFun Xeq q];linarith
  obtain ⟨F,F0,locF,injF,smF,data⟩:=chart g W sw met rg mn o q f (‖X q‖/8) fp rphys
    (by linarith only [large]) ball2 bounded positive av
  rw [Xeq] at smF data
  have distance:=physical_radial_distance_on_parameter_disk k X sX rk rp (by norm_num:(0:ℝ)≤38) F
    (fun z hz=>(locF z hz).contMDiffAt) (fun z _=>away (F z)) (fun z hz=>(data z hz).2.2.2.2)
  have impossible:=obstruct hN hu hn A finer regular hits outside reg p dbl o V pc away k scaled F
    (fun z hz=>(locF z hz).contMDiffAt.continuousAt.continuousWithinAt) injF (X ∘ F) (fun _ _=>rfl) smF
    (fun z hz=>(data z hz).1) (fun z hz=>(data z hz).2.1) (fun z hz=>⟨(data z hz).2.2.1,(data z hz).2.2.2.1⟩)
    (fun z hz=>(data z hz).2.2.2.2) distance
  rw [F0] at impossible
  exact impossible compact
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.filled_double_small_scaled_curvature_of_wide_radial_ball
