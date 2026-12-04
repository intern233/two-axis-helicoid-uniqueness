import TwoAxisHelicoid.PaperRawFilledDoubleCurvatureDecay
import TwoAxisHelicoid.PaperTrueTiltCrossesBarrierPlane
import TwoAxisHelicoid.PaperLocalOrdinarySpatialLengthBalls
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A definite physical tangent tilt on a genuine filled double leaf, very
near a prescribed position, produces an actual point of that same filled
leaf across the test plane, within controlled intrinsic distance. The
annular compactness, local curvature bound, and geodesic steps are derived
from the raw atlas. -/
theorem raw_filled_double_tilt_produces_a_point_across_the_plane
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
      ∀ c:RemovableLeafPoint (A.leaf x) S,∀ b∈ball o ρ,∀ η:ℝ,0<η →
        ∃ L₀ δ:ℝ,0<L₀ ∧ 0<δ ∧ ∀ q∈connectedComponentIn (P ⁻¹' ball o ρ) c,
          let r:=dist (P q) b
          0<r → r<δ → ∀ f:E3→L[ℝ]ℝ,‖f‖≤1 →
          (∃ v:TangentSpace 𝓘(ℝ,ℂ) q,
            let V:E3:=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) P q v
            ‖V‖=1 ∧ f V≤ -η) →
          ∃ y,dist q y≤L₀*r ∧ f (P y-b)≤ -r := by
  obtain ⟨u,up,decay⟩:=raw_filled_double_curvature_times_distance_tends_to_zero hN_cont hN_unit hN_perp a shrinks finer A blowup regular hits outside so oz
  obtain ⟨v,vp,complete⟩:=raw_filled_local_component_complete_except_two_points s a shrinks finer A blowup regular hits outside so oz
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
  let Y:=@RemovableLeafPoint.cartesian (A.leaf x) S
  have eq:coordinateToEuclidean ∘ Y=P:=funext (fun _=>surfaceEuclidean_toCartesian _)
  obtain ⟨ysm,yiso,rg,mn⟩:=A.filled_leaf_minimal_data finer regular reg
  have hu:ball o ρ⊆ball o u:=ball_subset_ball (min_le_left _ _)
  have hv:ball o ρ⊆ball o v:=ball_subset_ball (min_le_right _ _)
  have lip:=A.filled_leaf_position_nonexpanding finer regular reg
  have lips (q y:RemovableLeafPoint (A.leaf x) S):dist (P q) (P y)≤dist q y:=by simpa only [NNReal.coe_one,one_mul] using lip.dist_le_mul q y
  have pc(q:RemovableLeafPoint (A.leaf x) S) (r:ℝ) (rp:0<r):IsPreconnected (ball q r):=by
    have h:IsPathConnected (ball q r):=⟨q,mem_ball_self rp,fun t ht=>(intrinsicSurfaceMetric_short_paths g) q t r ht⟩
    exact h.isConnected.isPreconnected
  try dsimp only
  intro c b hb η ep
  obtain ⟨α,K,L₀,ap,kp,lp,cross⟩:=small_weighted_curvature_tilt_forces_physical_plane_crossing ep
  obtain ⟨m,mp,smaller⟩:=decay x reg p dbl c b (hu hb) K kp
  obtain ⟨z₁,z₂,closed⟩:=complete x reg c
  obtain ⟨w,wp,balls⟩:=local_quarter_balls_of_two_exceptional_positions g P o b z₁ z₂ (hv hb) c lip
    (by intro seq hc cu z hz ne1 ne2 cv;obtain ⟨y,_,_,cy⟩:=closed seq hc cu z hz ne1 ne2 cv;exact ⟨y,cy⟩)
  let δ:=min ((min m w)/(L₀+3)) ((ρ-dist b o)/(2*L₀+2))
  have inside:dist b o<ρ:=hb
  have dp:0<δ:=lt_min (div_pos (lt_min mp wp) (by linarith)) (div_pos (by linarith) (by linarith))
  refine ⟨L₀,δ,lp,dp,?_⟩
  intro q hq rp near f fn tilt
  let r:=dist (P q) b
  change 0<r at rp
  change r<δ at near
  have mnear:r*(L₀+3)< min m w:=(lt_div_iff₀ (by linarith)).mp (near.trans_le (min_le_left _ _))
  have room:r*(2*L₀+2)<ρ-dist b o:=(lt_div_iff₀ (by linarith)).mp (near.trans_le (min_le_right _ _))
  have outer:dist (P q) o+(2*L₀)*r<ρ:=by nlinarith only [dist_triangle (P q) b o,show dist (P q) b=r from rfl,room,rp]
  have inc:=intrinsic_closed_ball_in_spatial_component P pc lips o ρ c q hq (show 0<(2*L₀)*r by positivity) outer
  have roomm:(L₀+2)*r< m:=by nlinarith only [mnear,min_le_left m w,rp]
  have roomw:(L₀+2)*r<w:=by nlinarith only [mnear,min_le_right m w,rp]
  have meters (y) (l:ℝ) (ln:0≤l):riemannianEDistOf g q y≤ENNReal.ofReal l ↔ dist q y≤l:=by
    rw [←intrinsicSurfaceMetric_edist,edist_dist,ENNReal.ofReal_le_ofReal_iff ln]
  have pos(y) (hy:riemannianEDistOf g q y≤ENNReal.ofReal ((2*L₀)*r)):
      y∈connectedComponentIn (P ⁻¹' ball o ρ) c:=inc (by rw [mem_closedBall,dist_comm];exact (meters _ _ (by positivity)).mp hy)
  have result:=cross g Y ysm yiso rg mn q b f fn
  let F:=physicalTangentFrame g (coordinateToEuclidean ∘ Y) yiso
  have tilted:∃ z:ℂ,‖z‖=1 ∧ f (F q z)≤ -η:=by
    obtain ⟨t,vel,down⟩:=tilt
    let z:ℂ:=(DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.normalFrame g q).symm t
    have same:F q z=(mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) P q t : E3):=by
      change mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Y) q ((DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.normalFrame g q) (_))=_
      rw [ContinuousLinearEquiv.apply_symm_apply,eq]
    exact ⟨z,((F q).norm_map z).symm.trans ((congrArg (fun v:E3=>‖v‖) same).trans vel),same ▸ down⟩
  have uq:dist ((coordinateToEuclidean ∘ Y) q) b=r:=congrArg (fun H:_→E3=>dist (H q) b) eq
  obtain ⟨y,disty,alt⟩:=result (uq ▸ rp) tilted (by
    intro y hy lo hi
    simp only [eq] at hy lo hi ⊢
    exact balls y (connectedComponentIn_mono c (preimage_mono hv) (pos y hy)) ((mul_pos ap rp).trans_le lo) (hi.trans_lt roomw)) (by
    intro y hy lo hi
    simp only [eq] at hy lo hi ⊢
    exact (smaller y (connectedComponentIn_mono c (preimage_mono hu) (pos y hy)) (hi.trans_lt roomm)).le)
  simp only [eq] at disty alt
  exact ⟨y,(meters y _ (by positivity)).mp disty,alt⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_filled_double_tilt_produces_a_point_across_the_plane
