import TwoAxisHelicoid.PaperIsolatedHalfspaceLeafPlanar
import TwoAxisHelicoid.PaperPlanarLeafTangent
import TwoAxisHelicoid.HeightLevelMaximum

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace Manifold
open scoped Topology Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A nonnegative physical height on an actual regular leaf is either positive
everywhere or identically zero. Local harmonicity is used in the real
isothermal parameters, with no global orientability requirement. -/
theorem BlowdownRegularAtlas.intrinsicLeaf_height_strong_minimum
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L\S)
    (T:E3→L[ℝ]ℝ) (nn:∀ p:IntrinsicBlowdownLeaf A x,0≤T p.position) :
    (∀ p:IntrinsicBlowdownLeaf A x,0<T p.position) ∨ ∀ p:IntrinsicBlowdownLeaf A x,T p.position=0 := by
  by_cases positive:∀ p:IntrinsicBlowdownLeaf A x,0<T p.position
  · exact Or.inl positive
  right
  push Not at positive
  obtain ⟨b,bb⟩:=positive
  have zb:T b.position=0:=le_antisymm bb (nn b)
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_pathConnected reg
  let h:=fun p:IntrinsicBlowdownLeaf A x=>-T p.position
  have harm (p:IntrinsicBlowdownLeaf A x):HarmonicAt (h ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p):=by
    let e:=chartAt ℂ p
    have data:=(A.intrinsicLeaf_chart_geometry reg e (chart_mem_atlas ℂ p)).2
    have spatial:=(physical_geometry_of_harmonic_immersion_chart e data (e.map_source (mem_chart_source ℂ p))).1
    have eq:h ∘ e.symm=(-T) ∘ (coordinateToEuclidean ∘ (IntrinsicBlowdownLeaf.cartesian A ∘ e.symm)):=by
      funext z
      change -T ((e.symm z).position)= -T (coordinateToEuclidean (WithLp.ofLp (e.symm z).position))
      exact congrArg (fun y:E3=> -T y) (surfaceEuclidean_toCartesian _).symm
    rw [show chartAt ℂ p=e from rfl,eq]
    exact spatial.comp_CLM (-T)
  let e:=chartAt ℂ b
  have src:b∈e.source:=mem_chart_source ℂ b
  have m:IsLocalMax (h ∘ e.symm) (e b):=by
    apply Eventually.of_forall
    intro z
    change -T (e.symm z).position ≤ -T (e.symm (e b)).position
    rw [e.left_inv src,zb]
    exact neg_le_neg (nn (e.symm z))
  have plateau:=harmonic_eventually_constant_at_local_max (harm b) m
  have seed:h=ᶠ[𝓝 b] 0:=by
    filter_upwards [e.open_source.mem_nhds src,(e.continuousAt src).eventually plateau] with q hq val
    change h (e.symm (e q))=h (e.symm (e b)) at val
    rw [e.left_inv hq,e.left_inv src] at val
    change h q=0
    simpa [h,zb] using val
  have all:=analytic_equation_continues_in_local_charts (f:=h)
    (fun p=>⟨chartAt ℂ p,mem_chart_source ℂ p,_root_.HarmonicAt.analyticAt (harm p)⟩) seed
  intro p
  simpa [h] using all p

/-- The physical halfspace conclusion allows a closed halfspace and an
actual contact point without presupposing a strong maximum principle. -/
theorem BlowdownRegularAtlas.isolated_halfstable_closed_halfspace_leaf_planar
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) {x:E3} (regular:x∈L\S)
    (atOrigin:(0:E3)∈S) (isolated:S⊆{0})
    (bounded:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (T:E3→L[ℝ]ℝ) (unit:‖T‖≤1) (nonnegative:∀ q:IntrinsicBlowdownLeaf A x,0≤T q.position)
    {c:ℝ} (half:1/2≤c) :
    letI:=A.intrinsicLeafTopology regular
    letI:=A.intrinsicLeafChartedSpace regular
    letI:=A.intrinsicLeaf_isManifold regular
    letI:=A.intrinsicLeaf_hausdorff regular
    letI:=(A.intrinsicLeaf_countability regular).1
    let g:=A.intrinsicLeafInducedMetric regular
    (∀ u:IntrinsicBlowdownLeaf A x→ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ u → HasCompactSupport u →
      0 ≤ intrinsicJacobiEnergy g (fun p=>c*(-2*surfaceGaussianCurvature g p)) u) →
      ∃ b:ℝ,0≤b ∧ A.leaf x⊆{p:E3|T p=b} := by
  let _:=A.intrinsicLeafTopology regular
  let _:=A.intrinsicLeafChartedSpace regular
  let _:=A.intrinsicLeaf_isManifold regular
  let _:=A.intrinsicLeaf_hausdorff regular
  let _:=(A.intrinsicLeaf_countability regular).1
  dsimp only
  intro st
  rcases A.intrinsicLeaf_height_strong_minimum regular T nonnegative with positive|zero
  · obtain ⟨b,bp,h⟩:=A.isolated_halfstable_halfspace_leaf_planar finer regular atOrigin isolated bounded hits outside T unit positive half st
    exact ⟨b,bp.le,h⟩
  · exact ⟨0,le_rfl,fun y hy=>zero ⟨y,hy⟩⟩
end TwoAxisHelicoid.Paper
