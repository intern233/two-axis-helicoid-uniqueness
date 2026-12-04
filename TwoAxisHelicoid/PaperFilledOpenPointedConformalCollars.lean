import TwoAxisHelicoid.PaperPointedConformalCollarOfCompactBall
import TwoAxisHelicoid.PaperOpenHarmonicImmersionCharts
import TwoAxisHelicoid.PaperFilledLeafMinimalParameter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold Bundle InnerProductSpace
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Each actual compact metric ball on an open piece of a filled leaf
can be covered by a pointed harmonic unit disk for the physical immersion.
The open piece and its metric can both be incomplete. -/
theorem BlowdownRegularAtlas.filled_open_compact_ball_pointed_conformal_cover
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {x:E3} (reg:x∈L \ S)
    (o:E3) :
    letI:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
    letI:=(A.removableLeafChartCore finer regular reg).toChartedSpace
    letI:=A.removableLeaf_isManifold finer regular reg
    ∀ (V:TopologicalSpace.Opens (RemovableLeafPoint (A.leaf x) S)),IsPreconnected (V:Set (RemovableLeafPoint (A.leaf x) S)) →
    ∀ (k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) V) (q:V) (R:ℝ),0<R →
      IsCompact {w|riemannianEDistOf k q w≤ENNReal.ofReal (2*R+1)} →
    ∃ (U:Set V) (F:RiemannUnitDisk→V)
        (_loc:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F) (inside:∀ z,F z∈U),
        IsCoveringMap (fun z:RiemannUnitDisk=>(⟨F z,inside z⟩:U)) ∧
        F ⟨0,mem_ball_self zero_lt_one⟩=q ∧
        ({w|riemannianEDistOf k q w≤ENNReal.ofReal (2*R)}⊆U) ∧
        ∃ Z:ℂ→E3,(∀ z:RiemannUnitDisk,(F z).val.position-o=Z z) ∧ ContDiffOn ℝ ∞ Z unitDiskOpen ∧
        (∀ z∈unitDiskOpen,HarmonicAt Z z) ∧
        (∀ z∈unitDiskOpen,⟪fderiv ℝ Z z 1,fderiv ℝ Z z I⟫=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧
        (∀ z∈unitDiskOpen,Injective (fderiv ℝ Z z)) := by
  let _:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
  let _:=(A.removableLeafChartCore finer regular reg).toChartedSpace
  let _:=A.removableLeaf_isManifold finer regular reg
  let _:=A.removableLeaf_hausdorff finer regular reg
  let _:=(A.removableLeaf_connected_countable finer regular reg).2.2
  let _:LocallyCompactSpace (RemovableLeafPoint (A.leaf x) S):=ChartedSpace.locallyCompactSpace ℂ _
  intro V pc k q R rp compact
  let _:PreconnectedSpace V:=Subtype.preconnectedSpace pc
  let _:LocallyCompactSpace V:=V.isOpen.locallyCompactSpace
  let i:V→RemovableLeafPoint (A.leaf x) S:=Subtype.val
  let loc:=isLocalDiffeomorph_subtype_val (I:=𝓘(ℝ,ℂ)) V
  let Y:=@RemovableLeafPoint.cartesian (A.leaf x) S
  let X:=coordinateToEuclidean ∘ Y
  let g:=A.removableLeafInducedMetric finer regular reg
  obtain ⟨sy,physical,_,_⟩:=A.filled_leaf_minimal_data finer regular reg
  have spec(p):HarmonicImmersionChart Y (chartAt ℂ p):=(A.removableLeaf_chart_geometry finer regular reg _ (chart_mem_atlas ℂ p)).2
  have full(F:ℂ→V)(hF:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F):=A.filled_real_plane_harmonic_parameter finer regular reg
      (i ∘ F) (isLocalDiffeomorph_comp loc hF)
  have sx:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X:=coordinateToEuclidean.contDiff.contMDiff.comp sy
  have metric (p:V) (v w:TangentSpace 𝓘(ℝ,ℂ) p):(localPullMetric g i loc).inner p v w=
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (X ∘ i) p v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (X ∘ i) p w):=by
    rw [localPullMetric_inner,mfderiv_comp p ((sx _).mdifferentiableAt (by simp)) ((loc.contMDiff _).mdifferentiableAt (by simp))]
    exact (physical _ _ _).symm
  obtain ⟨U,F,ld,h,cover,cent,room,Z,eq,sz,hz,iso,inj⟩:=physical_compact_ball_has_actual_pointed_conformal_cover
    (Y ∘ i) (sy.comp loc.contMDiff) o (actual_harmonic_immersion_charts_on_open_part Y spec V) full
    (localPullMetric g i loc) metric k q rp compact
  refine ⟨U,F,ld,h,cover,cent,room,Z,?_,sz,hz,iso,inj⟩
  intro z
  exact (congrArg (fun v:E3=>v-o) (surfaceEuclidean_toCartesian (F z).val.position)).symm.trans (eq z)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.filled_open_compact_ball_pointed_conformal_cover
