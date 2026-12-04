import TwoAxisHelicoid.PaperRadialBallsInsidePuncturedComponents
import TwoAxisHelicoid.PaperMetricBallInSpatialComponent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold Bundle
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Intrinsic balls on the entire uncut surface are compact if their spatial
closed balls lie in the region where intrinsic Cauchy sequences attain their
spatial limits. Only sequences in the fixed component are needed. -/
theorem compact_ordinary_intrinsic_ball_of_spatial_attainment
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [PreconnectedSpace M] (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (X:M→E3) (p:M) {R:ℝ} (rn:0≤R) (U:Set M) :
    letI:=intrinsicSurfaceMetric g
    LipschitzWith 1 X → closedBall p R⊆U →
    (∀ u:ℕ→M,(∀ n,u n∈U) → CauchySeq u → ∀ z∈closedBall (X p) R,
      Tendsto (X ∘ u) atTop (𝓝 z) → ∃ q,Tendsto u atTop (𝓝 q)) →
      IsCompact {q|riemannianEDistOf g p q≤ENNReal.ofReal R} := by
  let _:=intrinsicSurfaceMetric g
  let _:LocallyCompactSpace M:=ChartedSpace.locallyCompactSpace ℂ M
  intro lip sub attain
  rw [←intrinsicSurfaceMetric_closedBall g p rn]
  apply local_compact_length_ball_of_complete_radii p rn (fun r hr δ hd=>intrinsic_closed_ball_small_thickening g p hr hd)
  intro r _ rR
  apply completeSpace_coe_iff_isComplete.mp
  apply Metric.complete_of_cauchySeq_tendsto
  intro v cv
  let u:=fun n:ℕ=>(v n).val
  have cu:CauchySeq u:=uniformContinuous_subtype_val.comp_cauchySeq cv
  obtain ⟨z,cz⟩:=cauchySeq_tendsto_of_complete (lip.uniformContinuous.comp_cauchySeq cu)
  have ins(n):u n∈closedBall p R:=(closedBall_subset_closedBall rR) (v n).property
  have near(n):X (u n)∈closedBall (X p) R:=by
    apply (lip.dist_le_mul (u n) p).trans
    simpa only [NNReal.coe_one,one_mul] using (show dist (u n) p≤R from ins n)
  obtain ⟨q,cq⟩:=attain u (fun n=>sub (ins n)) cu z
    (isClosed_closedBall.mem_of_tendsto cz (.of_forall near)) cz
  have member:q∈closedBall p r:=isClosed_closedBall.mem_of_tendsto cq (.of_forall (fun n=>(v n).property))
  exact ⟨⟨q,member⟩,tendsto_subtype_rng.mpr cq⟩

/-- A small ordinary quarter-radius ball based near the unique possible
missing position fits in an annulus on which all spatial limits are attained. -/
theorem local_quarter_balls_of_two_exceptional_positions
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [PreconnectedSpace M] (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (X:M→E3) (o b v w:E3) {ρ:ℝ} (hb:b∈ball o ρ) (c:M) :
    letI:=intrinsicSurfaceMetric g
    let U:=connectedComponentIn (X ⁻¹' ball o ρ) c
    LipschitzWith 1 X →
    (∀ u:ℕ→M,(∀ n,u n∈U) → CauchySeq u → ∀ z∈ball o ρ,z≠v → z≠w →
      Tendsto (X ∘ u) atTop (𝓝 z) → ∃ q,Tendsto u atTop (𝓝 q)) →
    ∃ d:ℝ,0<d ∧ ∀ p∈U,0<dist (X p) b → dist (X p) b<d →
      IsCompact {q|riemannianEDistOf g p q≤ENNReal.ofReal (dist (X p) b/4)} := by
  let _:=intrinsicSurfaceMetric g
  intro U lip attain
  let E:Set E3:={v,w} \ {b}
  have ef:E.Finite:=((Set.finite_singleton w).insert v).subset Set.sdiff_subset
  have outside:b∈Eᶜ:=fun h=>h.2 rfl
  obtain ⟨s,sp,good⟩:=Metric.mem_nhds_iff.mp (inter_mem (isOpen_ball.mem_nhds hb) (ef.isClosed.isOpen_compl.mem_nhds outside))
  let d:=min (s/4) ((ρ-dist b o)/4)
  have room:dist b o<ρ:=hb
  refine ⟨d,lt_min (by positivity) (by linarith),?_⟩
  intro p hp pr near
  let r:=dist (X p) b
  have e1:r<s/4:=near.trans_le (min_le_left _ _)
  have e2:r<(ρ-dist b o)/4:=near.trans_le (min_le_right _ _)
  have pc(q:M) (r:ℝ) (rp:0<r):IsPreconnected (ball q r):=by
    have hp:IsPathConnected (ball q r):=⟨q,mem_ball_self rp,fun t h=>(intrinsicSurfaceMetric_short_paths g) q t r h⟩
    exact hp.isConnected.isPreconnected
  have ballInside:=intrinsic_closed_ball_in_spatial_component X pc
    (fun x y=>by simpa only [NNReal.coe_one,one_mul] using lip.dist_le_mul x y) o ρ c p hp (show 0<r/4 by positivity)
    (by linarith [dist_triangle (X p) b o] : dist (X p) o+r/4<ρ)
  apply compact_ordinary_intrinsic_ball_of_spatial_attainment g X p (by positivity : 0≤r/4) U lip ballInside
  intro u hu cu z hz cz
  have close:dist z (X p)≤r/4:=hz
  have znear:z∈ball b s:=by change dist z b<s;linarith [dist_triangle z (X p) b]
  have zb:z≠b:=by intro eq;subst z;rw [dist_comm] at close;change r≤r/4 at close;linarith
  have gg:=good znear
  exact attain u hu cu z gg.1 (fun eq=>gg.2 ⟨Or.inl eq,zb⟩) (fun eq=>gg.2 ⟨Or.inr eq,zb⟩) cz

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_ordinary_intrinsic_ball_of_spatial_attainment
#print axioms TwoAxisHelicoid.Paper.local_quarter_balls_of_two_exceptional_positions
