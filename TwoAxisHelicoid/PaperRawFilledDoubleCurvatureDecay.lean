import TwoAxisHelicoid.PaperRawCenteredInverseRadiusBound
import TwoAxisHelicoid.PaperRawPrescribedRadialNeighborhoods
import TwoAxisHelicoid.PaperFilledDoubleSmallWeightedCurvature
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- At every sufficiently localized nonzero singular center of the original
blowdown, on each connected piece of any genuinely double-sheeted filled
leaf, the curvature times the distance to *any* chosen point tends to zero
as the physical position approaches that point within the piece. An arbitrary
singular locus is allowed; neither isolatedness nor area growth is assumed. -/
theorem raw_filled_double_curvature_times_distance_tends_to_zero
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
      ∀ c:RemovableLeafPoint (A.leaf x) S,∀ b∈ball o ρ,∀ e:ℝ,0<e →
        ∃ δ:ℝ,0<δ ∧ ∀ q∈connectedComponentIn (P ⁻¹' ball o ρ) c,dist (P q) b<δ →
          dist (P q) b*surfaceCurvatureScale (@RemovableLeafPoint.cartesian (A.leaf x) S) q<e := by
  obtain ⟨u,up,coarse⟩:=raw_filled_double_local_inverse_radius_curvature hN_cont hN_unit hN_perp a shrinks finer A blowup regular hits outside so oz
  obtain ⟨v,vp,balls⟩:=raw_filled_radial_neighborhoods_with_prescribed_outer_bound s a shrinks finer A blowup regular hits outside so oz
  let ρ:=min u v
  refine ⟨ρ,lt_min up vp,?_⟩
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
  intro c b hb e ep
  let K:ℝ:=24*universalStableCurvatureConstant
  have large:8≤K:=by dsimp [K];linarith [universalStableCurvatureConstant_ge_one]
  obtain ⟨R,Rp,small⟩:=filled_double_weighted_curvature_of_wide_uniformly_bounded_piece large ep
  have hu:ball o ρ⊆ball o u:=ball_subset_ball (min_le_left _ _)
  have hv:ball o ρ⊆ball o v:=ball_subset_ball (min_le_right _ _)
  obtain ⟨w,wp,outer,inv⟩:=coarse x reg p dbl c b (hu hb)
  obtain ⟨t,tp,tw,rad⟩:=balls x reg c b (hv hb) w wp
  let δ:=min t (t/Real.exp R)
  have dp:0<δ:=lt_min tp (div_pos tp (Real.exp_pos _))
  refine ⟨δ,dp,?_⟩
  intro q inK near
  change dist (P q) b*surfaceCurvatureScale (@RemovableLeafPoint.cartesian (A.leaf x) S) q<e
  by_cases zero:P q=b
  · simpa only [zero,dist_self,zero_mul] using ep
  have qu:q∈connectedComponentIn (P ⁻¹' ball o u) c:=connectedComponentIn_mono c (preimage_mono hu) inK
  have qv:q∈connectedComponentIn (P ⁻¹' ball o v) c:=connectedComponentIn_mono c (preimage_mono hv) inK
  have sm:=(A.removableLeaf_position_immersion finer regular reg).1
  let U:=puncturedSpatialComponent P sm.continuous b t q
  let i:U→RemovableLeafPoint (A.leaf x) S:=Subtype.val
  let X:U→E3:=fun z=>P (i z)-b
  have src(q':U):P (i q')∈ball b t \ {b}:=connectedComponentIn_subset (P ⁻¹' (ball b t \ {b})) q q'.property
  have pc:IsPreconnected (U:Set (RemovableLeafPoint (A.leaf x) S)):=isPreconnected_connectedComponentIn
  have inc:(U:Set (RemovableLeafPoint (A.leaf x) S))⊆connectedComponentIn (P ⁻¹' ball o u) c:=by
    rw [connectedComponentIn_eq qu]
    apply connectedComponentIn_mono
    intro z hz
    exact outer (ball_subset_ball tw hz.1)
  have bound(z:U):‖X z‖*surfaceCurvatureScale (@RemovableLeafPoint.cartesian (A.leaf x) S) (i z)≤K:=
    inv (i z) (inc z.property) (lt_of_lt_of_le (src z).1 tw)
  have qin:q∈P ⁻¹' (ball b t \ {b}):=⟨near.trans_le (min_le_left _ _),zero⟩
  let base:U:=⟨q,mem_connectedComponentIn qin⟩
  obtain ⟨k,scaled,compact⟩:=rad q qv
  have quiet:‖X base‖*Real.exp R<t:=(lt_div_iff₀ (Real.exp_pos R)).mp (near.trans_le (min_le_right _ _))
  have ans:=small hN_cont hN_unit hN_perp A finer regular hits outside reg p dbl b U pc
    (fun z=>sub_ne_zero.mpr (src z).2) k scaled bound base (compact base R (by linarith) quiet)
  exact ans
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_filled_double_curvature_times_distance_tends_to_zero
