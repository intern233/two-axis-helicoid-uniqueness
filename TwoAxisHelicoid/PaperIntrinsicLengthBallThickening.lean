import TwoAxisHelicoid.IntrinsicSurfaceMetric
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Bundle Manifold
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A point at intrinsic distance at most r+δ/2 lies within δ of the intrinsic closed r-ball. This follows by taking a curve whose Riemannian length is less than r+δ and splitting it on the r-sphere. -/
theorem intrinsic_closed_ball_small_thickening {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [PreconnectedSpace M]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (q:M) {r δ:ℝ} (rn:0≤r) (dp:0<δ):
    letI:=intrinsicSurfaceMetric g
    closedBall q (r+δ/2)⊆thickening δ (closedBall q r) := by
  let _:=intrinsicSurfaceMetric g
  let _:RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ):M→Type _):=⟨g.toRiemannianMetric⟩
  intro y hy
  change dist y q≤r+δ/2 at hy
  by_cases inside:dist y q≤r
  · exact mem_thickening_iff.mpr ⟨y,inside,by simpa using dp⟩
  have ed (x y:M):ENNReal.ofReal (dist x y)=riemannianEDist 𝓘(ℝ,ℂ) x y:=
    (edist_dist x y).symm.trans (intrinsicSurfaceMetric_edist g x y)
  have dshort:riemannianEDist 𝓘(ℝ,ℂ) q y<ENNReal.ofReal (r+δ):=by
    rw [←ed,dist_comm q y]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mpr (by linarith)
  obtain ⟨γ,start,finish,sm,short⟩:=exists_lt_of_riemannianEDist_lt dshort
  let f:=fun t:ℝ=>dist (γ t) q
  have cf:ContinuousOn f (Icc 0 1):=fun z hz=>(sm.continuousOn z hz).tendsto.dist tendsto_const_nhds
  obtain ⟨t,ht,eq⟩:=intermediate_value_Icc zero_le_one cf (show r∈Icc (f 0) (f 1) by
    simpa [f,start,finish] using And.intro rn (le_of_not_ge inside))
  change dist (γ t) q=r at eq
  have firstPart:=riemannianEDist_le_pathELength (sm.mono (Icc_subset_Icc le_rfl ht.2)) start rfl ht.1
  have secondPart:=riemannianEDist_le_pathELength (sm.mono (Icc_subset_Icc ht.1 le_rfl)) rfl finish ht.2
  have total:ENNReal.ofReal (dist q (γ t)+dist (γ t) y)<ENNReal.ofReal (r+δ):=by
    rw [ENNReal.ofReal_add dist_nonneg dist_nonneg,ed,ed]
    exact ((add_le_add firstPart secondPart).trans_eq (pathELength_add ht.1 ht.2)).trans_lt short
  have real:dist q (γ t)+dist (γ t) y<r+δ:=(ENNReal.ofReal_lt_ofReal_iff_of_nonneg (add_nonneg dist_nonneg dist_nonneg)).mp total
  rw [dist_comm q (γ t),eq,dist_comm (γ t) y] at real
  exact mem_thickening_iff.mpr ⟨γ t,eq.le,by linarith⟩

end TwoAxisHelicoid.Paper
