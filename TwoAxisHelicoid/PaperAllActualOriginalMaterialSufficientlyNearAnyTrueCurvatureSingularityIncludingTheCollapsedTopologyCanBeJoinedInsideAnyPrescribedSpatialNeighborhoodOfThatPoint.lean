import TwoAxisHelicoid.PaperAUniformFractionOfCoreAccessOnTheUnmarkedOriginalSurfaceForcesEveryNoncentralFlatPlaneOfEveryBlowdownToHaveItsActualCurvatureColumnInsideAnExplicitBallWheneverSupportCrossesThePlane
import TwoAxisHelicoid.PaperAllOriginalMaterialPointsSufficientlyNearEveryNonzeroBlowdownSingularityAreJoinedInsideAnyPrescribedSpatialBall

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- The collapsed genus also has local material connectivity, by the fixed
original core capture. At every other genuine singularity it follows from
the original disk geometry. -/
theorem RawEndLimit.at_every_actual_curvature_singularity_including_the_collapsed_core_all_original_material_near_the_point_can_be_joined_in_any_prescribed_spatial_neighborhood
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a) {z:E3}(zs:z∈D.P) (r:ℝ) (rp:0<r):
    let Y:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∃δ>0,∀ᶠ i in (D.l:Filter ℕ),∀u v:s.carrier,Y i u∈ball z δ → Y i v∈ball z δ →
      JoinedIn ((Y i) ⁻¹' ball z r) u v := by
  intro Y
  by_cases zero:z=0
  · subst z
    obtain ⟨core⟩ := s.topologicalType.surjective.nonempty
    obtain ⟨C,cp,cap⟩:=one_uniform_capture_factor_of_the_original_surface_joins_all_material_in_every_rescaled_ball_to_its_fixed_core s core
    let δ:=r/C
    have dp:0<δ:=div_pos rp cp
    refine ⟨δ,dp,?_⟩
    have id:C*δ=r := by dsimp [δ];field_simp
    have captured:=cap D δ dp
    rw [id] at captured
    let _ :LocallyPathConnectedSpace s.carrier:=ChartedSpace.locallyPathConnectedSpace ℂ _
    filter_upwards [captured] with i join u v un vn
    let V:=(Y i) ⁻¹' ball 0 r
    have uC:u∈connectedComponentIn V core:=join u (mem_ball_zero_iff.mp un)
    have vC:v∈connectedComponentIn V core:=join v (mem_ball_zero_iff.mp vn)
    have ct:Continuous (Y i):=(continuous_const (y:=a i)).smul (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
    have op:IsOpen V:=isOpen_ball.preimage ct
    have inside:core∈V:=by
      by_contra miss
      rw [connectedComponentIn_eq_empty miss] at uC
      exact uC
    have pc:IsPathConnected (connectedComponentIn V core):=(op.connectedComponentIn.isConnected_iff_isPathConnected).mp (isConnected_connectedComponentIn_iff.mpr inside)
    exact (pc.joinedIn u uC v vC).mono (connectedComponentIn_subset V core)
  obtain ⟨δ,dp,joins⟩:=every_pair_of_original_material_samples_sufficiently_near_a_nonzero_true_singularity_is_joined_in_any_prescribed_spatial_ball s D.atlas.positive D.shrinks zero (D.singular z zs) r rp
  exact ⟨δ,dp,D.finer joins⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.at_every_actual_curvature_singularity_including_the_collapsed_core_all_original_material_near_the_point_can_be_joined_in_any_prescribed_spatial_neighborhood
