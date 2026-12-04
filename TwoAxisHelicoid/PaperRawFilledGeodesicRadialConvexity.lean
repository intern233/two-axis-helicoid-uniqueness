import TwoAxisHelicoid.PaperRawFilledDoubleCurvatureDecay
import TwoAxisHelicoid.PaperLocalPhysicalGeodesicAcceleration
import TwoAxisHelicoid.PaperSquaredRadiusCurveConvexity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

open DifferentialGeometry.Geometry.Riemannian.Geodesic

/-- Along every local intrinsic geodesic of a genuine double leaf, the physical
squared radius has second derivative asymptotic to twice the squared speed,
uniformly over local directions in each fixed nearby component. -/
theorem raw_filled_double_geodesic_squared_radius_asymptotics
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
    {o:E3} (so:o∈S) (oz:o≠0) :
    ∃ ρ:ℝ,0<ρ ∧ ∀ (x:E3) (reg:x∈L \ S) (p:IntrinsicBlowdownLeaf A x),
      HasDoubleNormalSheets s N a l S L p.position →
      letI:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
      letI:=(A.removableLeafChartCore finer regular reg).toChartedSpace
      letI:=A.removableLeaf_isManifold finer regular reg
      letI:=A.removableLeaf_hausdorff finer regular reg
      letI:=(A.removableLeaf_connected_countable finer regular reg).2.1
      letI:=(A.removableLeaf_connected_countable finer regular reg).1
      letI:=intrinsicSurfaceMetric (A.removableLeafInducedMetric finer regular reg)
      let P:=@RemovableLeafPoint.position (A.leaf x) S
      ∀ c:RemovableLeafPoint (A.leaf x) S,∀ b∈ball o ρ,∀ ε:ℝ,0<ε → ∃ δ:ℝ,0<δ ∧
        ∀ (u:ℝ→RemovableLeafPoint (A.leaf x) S) (t:ℝ),
          u t∈connectedComponentIn (P ⁻¹' ball o ρ) c → dist (P (u t)) b<δ →
          ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 2 u t →
          HasGeodesicEquationAt (A.removableLeafInducedMetric finer regular reg) u t →
          let Z:=P ∘ u
          |deriv (deriv (fun y=>‖Z y-b‖^2)) t-2*‖deriv Z t‖^2|≤ε*‖deriv Z t‖^2 := by
  obtain ⟨ρ,pr,decay⟩:=raw_filled_double_curvature_times_distance_tends_to_zero hN_cont hN_unit hN_perp a shrinks finer A blowup regular hits outside so oz
  refine ⟨ρ,pr,?_⟩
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
  try dsimp only
  intro c b hb ε ep
  obtain ⟨δ,dp,small⟩:=decay x reg p dbl c b hb (ε/2) (half_pos ep)
  refine ⟨δ,dp,?_⟩
  intro u t hc hd su geod
  let Y:=@RemovableLeafPoint.cartesian (A.leaf x) S
  have eq:coordinateToEuclidean ∘ Y=P:=funext (fun _=>surfaceEuclidean_toCartesian _)
  obtain ⟨sm,iso,rg,mn⟩:=A.filled_leaf_minimal_data finer regular reg
  have bound:=actual_minimal_geodesic_ambient_acceleration_bound g Y sm iso u t su geod (rg _) (mn _)
  change ‖deriv (deriv ((coordinateToEuclidean ∘ Y) ∘ u)) t‖≤ surfaceCurvatureScale Y (u t)*‖deriv ((coordinateToEuclidean ∘ Y) ∘ u) t‖^2 at bound
  rw [eq] at bound
  have sp:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ P:=eq ▸ (coordinateToEuclidean.contDiff.contMDiff.comp sm)
  have sz:ContDiffAt ℝ 2 (P ∘ u) t:=contMDiffAt_iff_contDiffAt.mp (((sp _).of_le (by simp)).comp t su)
  apply (physical_curve_squared_radius_acceleration_error sz b bound).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h:=small (u t) hc hd
  rw [dist_eq_norm] at h
  change 2*(‖P (u t)-b‖*surfaceCurvatureScale Y (u t))≤ε
  linarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_filled_double_geodesic_squared_radius_asymptotics
