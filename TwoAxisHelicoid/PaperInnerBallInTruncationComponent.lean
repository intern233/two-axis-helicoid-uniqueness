import TwoAxisHelicoid.IntrinsicSurfaceMetric

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Manifold Bundle
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A strict margin between two intrinsic balls permits a near-shortest
physical path from the center to every point of the inner ball through the
outer one. Thus the inner closed ball is wholly inside the marked component
of every set enclosing the outer ball. -/
theorem intrinsic_inner_ball_subset_truncation_component
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p:M) {r t:ℝ} (rn:0≤r) (rt:r<t) {U:Set M}
    (outer:{z|riemannianEDistOf g p z≤ENNReal.ofReal t}⊆U):
    {z|riemannianEDistOf g p z≤ENNReal.ofReal r}⊆connectedComponentIn U p := by
  let _ : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M→Type _) := ⟨g.toRiemannianMetric⟩
  intro z hz
  have lt:Manifold.riemannianEDist 𝓘(ℝ,ℂ) p z<ENNReal.ofReal t:=
    hz.trans_lt (ENNReal.ofReal_lt_ofReal_iff (rn.trans_lt rt) |>.mpr rt)
  obtain ⟨γ,first,last,sm,len⟩:=Manifold.exists_lt_of_riemannianEDist_lt lt
  let K:=γ '' Icc (0:ℝ) 1
  have pre:IsPreconnected K:=isPreconnected_Icc.image γ sm.continuousOn
  have start:p∈K:=⟨0,⟨le_rfl,zero_le_one⟩,first⟩
  have stop:z∈K:=⟨1,⟨zero_le_one,le_rfl⟩,last⟩
  apply pre.subset_connectedComponentIn start _ stop
  rintro _ ⟨u,hu,rfl⟩
  apply outer
  have initialSegment:=sm.mono (Icc_subset_Icc le_rfl hu.2)
  have est:=Manifold.riemannianEDist_le_pathELength initialSegment first rfl hu.1
  exact est.trans (((Manifold.pathELength_mono (I:=𝓘(ℝ,ℂ)) (γ:=γ) le_rfl hu.2).trans_lt len).le)

/-- The collar margin used at the marked truncation has thickness one. -/
theorem twice_radius_ball_in_marked_component
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p:M) {R:ℝ} (rn:0≤R) {U:Set M}
    (outer:{z|riemannianEDistOf g p z≤ENNReal.ofReal (2*R+1)}⊆U):
    {z|riemannianEDistOf g p z≤ENNReal.ofReal (2*R)}⊆connectedComponentIn U p :=
  intrinsic_inner_ball_subset_truncation_component g p (by positivity) (by linarith) outer

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.intrinsic_inner_ball_subset_truncation_component
#print axioms TwoAxisHelicoid.Paper.twice_radius_ball_in_marked_component
