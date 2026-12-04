import TwoAxisHelicoid.PaperIntrinsicRadialCauchy
import TwoAxisHelicoid.PaperCompactBaseBallCovering
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold Bundle
open scoped Topology ContDiff Manifold ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A radial ball about an actual physical point is compact as long as
its explicit outer radius stays below the boundary, on a component
that attains ordinary Cauchy limits in the intervening punctured ball.
No completeness is needed beyond that ball. -/
theorem compact_radial_ball_before_outer_boundary
    {M T:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [PreconnectedSpace M] [MetricSpace T]
    (k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (i:M→T) (embedding:Topology.IsEmbedding i)
    (X:M→E3) (sx:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) 1 X) (away:∀ q,X q≠0)
    (speed:∀ (q:M) (v:TangentSpace 𝓘(ℝ,ℂ) q),Real.sqrt (k.inner q v v)=‖mvfderiv 𝓘(ℝ,ℂ) X q v‖/‖X q‖)
    {C:ℝ≥0} (lip:letI:=intrinsicSurfaceMetric k;LipschitzWith C i) (t:ℝ)
    (attain:∀ u:ℕ→M,CauchySeq (i ∘ u) → ∀ z:E3,z≠0 → ‖z‖<t → Tendsto (X ∘ u) atTop (𝓝 z) →
      ∃ q:M,Tendsto (i ∘ u) atTop (𝓝 (i q))) (p:M) {R:ℝ} (nn:0≤R) (outer:‖X p‖*Real.exp R<t) :
    IsCompact {q|riemannianEDistOf k p q≤ENNReal.ofReal R} := by
  let _:=intrinsicSurfaceMetric k
  let _:LocallyCompactSpace M:=ChartedSpace.locallyCompactSpace ℂ M
  rw [←intrinsicSurfaceMetric_closedBall k p nn]
  apply local_compact_length_ball_of_complete_radii p nn (fun r hr δ hd=>intrinsic_closed_ball_small_thickening k p hr hd)
  intro r _hr rR
  apply completeSpace_coe_iff_isComplete.mp
  apply Metric.complete_of_cauchySeq_tendsto
  intro v cv
  let u:=fun n:ℕ=>(v n).val
  have cu:CauchySeq u:=uniformContinuous_subtype_val.comp_cauchySeq cv
  obtain ⟨z,zn,sp⟩:=intrinsic_radial_cauchy_converges_spatially k sx away speed u cu
  obtain ⟨lr,_⟩:=intrinsic_radial_coordinates_lipschitz k sx away speed
  have bounds(n:ℕ):‖X (u n)‖≤‖X p‖*Real.exp R:=by
    have b:dist (Real.log ‖X (u n)‖) (Real.log ‖X p‖)≤R:=(lr.dist_le_mul (u n) p).trans
      (by simpa only [NNReal.coe_one,one_mul] using (v n).property.trans rR)
    have lb:Real.log ‖X (u n)‖≤Real.log ‖X p‖+R:=by
      rw [Real.dist_eq] at b
      linarith only [(abs_le.mp b).2]
    simpa only [Real.exp_log (norm_pos_iff.mpr (away _)),Real.exp_add] using Real.exp_le_exp.mpr lb
  have zb:‖z‖≤‖X p‖*Real.exp R:=le_of_tendsto sp.norm (Eventually.of_forall bounds)
  obtain ⟨q,ci⟩:=attain u (lip.uniformContinuous.comp_cauchySeq cu) z zn (zb.trans_lt outer) sp
  have cq:Tendsto u atTop (𝓝 q):=embedding.isInducing.tendsto_nhds_iff.mpr ci
  have member:q∈closedBall p r:=isClosed_closedBall.mem_of_tendsto cq (.of_forall (fun n=>(v n).property))
  exact ⟨⟨q,member⟩,tendsto_subtype_rng.mpr cq⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_radial_ball_before_outer_boundary
