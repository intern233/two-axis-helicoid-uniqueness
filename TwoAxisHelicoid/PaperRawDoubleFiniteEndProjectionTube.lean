import TwoAxisHelicoid.PaperRawDoubleFiniteEndTangentPlane
import TwoAxisHelicoid.PaperPlaqueHorizontalInverseChart
import TwoAxisHelicoid.PaperCauchyEndUniformNeighborhood
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Near any missing finite-distance end over a nonzero singular position,
the physical projection onto the plane of any actual singular graph frame is
a smooth local diffeomorphism throughout a fixed intrinsic tube. Its inverse
has uniformly bounded physical differential there. -/
theorem raw_filled_double_missing_end_has_uniform_horizontal_inverse_charts
    {s:PaperSurface} {N:s.carrier→E3}
    (hN_cont:Continuous N) (hN_unit:∀ p,‖N p‖=1)
    (hN_perp:∀ q v,⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v),N q⟫=0)
 (a:ℕ→ℝ) (shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V)
    {o:E3} (so:o∈S) (oz:o≠0) {h:ℝ} (hp:0<h) (Q:RawSingularCenteredGraph A o h) :
∀ (x:E3) (reg:x∈L \ S) (p:IntrinsicBlowdownLeaf A x),
      HasDoubleNormalSheets s N a l S L p.position →
      letI:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
      letI:=(A.removableLeafChartCore finer regular reg).toChartedSpace
      letI:=A.removableLeaf_isManifold finer regular reg
      letI:=A.removableLeaf_hausdorff finer regular reg
      letI:=(A.removableLeaf_connected_countable finer regular reg).2.1
      letI:=(A.removableLeaf_connected_countable finer regular reg).1
      letI:=intrinsicSurfaceMetric (A.removableLeafInducedMetric finer regular reg)
      let P:=@RemovableLeafPoint.position (A.leaf x) S
      ∀ u:ℕ→RemovableLeafPoint (A.leaf x) S,CauchySeq u → (¬∃ y,Tendsto u atTop (𝓝 y)) →
      Tendsto (P ∘ u) atTop (𝓝 o) →
      ∃ C d:ℝ,0<C ∧ 0<d ∧ ∀ᶠ n in atTop,∀ q,dist (u n) q<d →
        IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (Q.basePoint ∘ P) q ∧
        ∀ v:TangentSpace 𝓘(ℝ,ℂ) q,‖mvfderiv 𝓘(ℝ,ℂ) P q v‖≤C*‖mvfderiv 𝓘(ℝ,ℂ) (Q.basePoint ∘ P) q v‖ := by
  have raw:=raw_filled_double_finite_end_tangents_approach_singular_plaque hN_cont hN_unit hN_perp a shrinks finer A blowup regular hits outside so oz hp Q
  intro x reg p dbl
  let _:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
  let _:=(A.removableLeafChartCore finer regular reg).toChartedSpace
  let _:=A.removableLeaf_isManifold finer regular reg
  let _:=A.removableLeaf_hausdorff finer regular reg
  let _:=(A.removableLeaf_connected_countable finer regular reg).2.1
  let _:=(A.removableLeaf_connected_countable finer regular reg).1
  let g:=A.removableLeafInducedMetric finer regular reg
  let _:=intrinsicSurfaceMetric g
  let P:=@RemovableLeafPoint.position (A.leaf x) S
  let lip:=A.filled_leaf_position_nonexpanding finer regular reg
  have lips (q y:RemovableLeafPoint (A.leaf x) S):dist (P q) (P y)≤dist q y:=by simpa only [NNReal.coe_one,one_mul] using lip.dist_le_mul q y
  try dsimp only
  intro u cu missing cv
  obtain ⟨ε,C,ep,cp,chart⟩:=Q.tangent_control_gives_horizontal_inverse hp
  obtain ⟨smooth,imm⟩:=A.removableLeaf_position_immersion finer regular reg
  let property(q:RemovableLeafPoint (A.leaf x) S):Prop:=IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (Q.basePoint ∘ P) q ∧
      ∀ v:TangentSpace 𝓘(ℝ,ℂ) q,‖mvfderiv 𝓘(ℝ,ℂ) P q v‖≤C*‖mvfderiv 𝓘(ℝ,ℂ) (Q.basePoint ∘ P) q v‖
  obtain ⟨d,dp,all⟩:=uniform_neighborhood_of_asymptotic_sequence_tests cu property (by
    intro w near
    have cw:=cauchy_of_asymptotic_distance cu near
    have mw:¬∃ y,Tendsto w atTop (𝓝 y):=by
      rintro ⟨y,cy⟩
      exact missing ⟨y,cy.congr_dist (by simpa only [dist_comm] using near)⟩
    have nw:Tendsto (fun n=>dist (P (u n)) (P (w n))) atTop (𝓝 0):=
      squeeze_zero (fun _=>dist_nonneg) (fun n=>lips (u n) (w n)) near
    have limit:Tendsto (P ∘ w) atTop (𝓝 o):=cv.congr_dist nw
    have unit:=(raw x reg p dbl w cw mw limit).2.2 ε ep
    filter_upwards [unit] with n small
    exact chart P smooth (w n) (imm _) small)
  exact ⟨C,d,cp,dp,all⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_filled_double_missing_end_has_uniform_horizontal_inverse_charts
