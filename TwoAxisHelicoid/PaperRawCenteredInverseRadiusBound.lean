import TwoAxisHelicoid.PaperFilledDoubleLocalTwoPointCurvature
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Two exceptional spatial points in the curvature estimate yield an ordinary
inverse-radius curvature bound about *each* fixed center, after shrinking
the neighborhood of that center in the chosen connected piece. -/
theorem raw_filled_double_local_inverse_radius_curvature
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
      let X:=@RemovableLeafPoint.position (A.leaf x) S
      ∀ c:RemovableLeafPoint (A.leaf x) S,∀ b∈ball o ρ,∃ t:ℝ,0<t ∧ ball b t⊆ball o ρ ∧
        ∀ q∈connectedComponentIn (X ⁻¹' ball o ρ) c,dist (X q) b<t →
        dist (X q) b*surfaceCurvatureScale (@RemovableLeafPoint.cartesian (A.leaf x) S) q≤24*universalStableCurvatureConstant := by
  obtain ⟨ρ,pr,prev⟩:=raw_filled_double_piece_curvature_except_at_two_points hN_cont hN_unit hN_perp a shrinks finer A blowup regular hits outside so oz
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
  let X:=@RemovableLeafPoint.position (A.leaf x) S
  try dsimp only
  intro c b hb
  obtain ⟨v,w,curv⟩:=prev x reg p dbl c
  have avoid(y:E3):∃ d:ℝ,0<d ∧ ∀ z∈ball b d,z≠b → dist z b/2<dist z y:=by
    by_cases eq:y=b
    · refine ⟨1,zero_lt_one,fun z _ ne=>?_⟩
      rw [eq];exact half_lt_self (dist_pos.mpr ne)
    · have pos:0<dist b y:=dist_pos.mpr (Ne.symm eq)
      refine ⟨dist b y/3,by positivity,fun z hz _=>?_⟩
      have near:dist z b<dist b y/3:=hz
      have h:=dist_triangle b z y
      rw [dist_comm b z] at h
      linarith
  obtain ⟨u,up,uv⟩:=avoid v
  obtain ⟨j,jp,jw⟩:=avoid w
  let t:=min ((ρ-dist b o)/3) (min u j)
  have bo:dist b o<ρ:=hb
  have tp:0<t:=lt_min (by linarith) (lt_min up jp)
  have edge(z:E3)(hz:dist z b<t):dist z o+dist z b/2<ρ:=by
    have small:=hz.trans_le (min_le_left _ _)
    linarith [dist_triangle z b o]
  refine ⟨t,tp,fun z hz=>(le_add_of_nonneg_right (by positivity : 0≤dist z b/2)).trans_lt (edge z hz),?_⟩
  intro q hq near
  change dist (X q) b*surfaceCurvatureScale (@RemovableLeafPoint.cartesian (A.leaf x) S) q≤24*universalStableCurvatureConstant
  by_cases zero:X q=b
  · rw [zero,dist_self,zero_mul]
    linarith [universalStableCurvatureConstant_ge_one]
  have nz:0<dist (X q) b:=dist_pos.mpr zero
  have h:=curv q hq (dist (X q) b/2) (half_pos nz) (edge _ near)
    (uv _ (near.trans_le ((min_le_right _ _).trans (min_le_left _ _))) zero)
    (jw _ (near.trans_le ((min_le_right _ _).trans (min_le_right _ _))) zero)
  linarith only [h]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_filled_double_local_inverse_radius_curvature
