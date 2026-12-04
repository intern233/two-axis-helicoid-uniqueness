import TwoAxisHelicoid.PaperPhysicalRadialMetricOnLocalParts
import TwoAxisHelicoid.PaperLocalFilledPieceCompleteness
import TwoAxisHelicoid.PaperComponentTruncationPlaneCover
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Metric
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

def puncturedSpatialComponent {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (P:M→E3) (cP:Continuous P) (b:E3) (t:ℝ) (c:M) : TopologicalSpace.Opens M := by
  let _:LocallyConnectedSpace M:=ChartedSpace.locallyConnectedSpace ℂ M
  exact ⟨connectedComponentIn (P ⁻¹' (ball b t \ {b})) c,((isOpen_ball.sdiff isClosed_singleton).preimage cP).connectedComponentIn⟩

/-- On a punctured physical ball component with the ordinary interior
Cauchy extension property, the genuine reciprocal-radius metric has
compact closed balls at each scale allowed by the explicit logarithmic
distance to its outer sphere. -/
theorem punctured_spatial_component_has_compact_radial_balls
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [PreconnectedSpace M]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (P:M→E3) (sm:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ P)
    (ind:∀ p v,g.inner p v v=‖mvfderiv 𝓘(ℝ,ℂ) P p v‖^2)
    (b:E3) (t:ℝ) (tp:0<t) (c:M) :
    let U:=puncturedSpatialComponent P sm.continuous b t c
    let i:U→M:=Subtype.val
    let loc:=isLocalDiffeomorph_subtype_val (I:=𝓘(ℝ,ℂ)) U
    let X:U→E3:=fun p=>P (i p)-b
    (letI:=intrinsicSurfaceMetric g
     ∀ u:ℕ→U,CauchySeq (i ∘ u) → ∀ z∈ball b t,z≠b → Tendsto (P ∘ i ∘ u) atTop (𝓝 z) →
       ∃ q:M,Tendsto (i ∘ u) atTop (𝓝 q) ∧ P q=z) →
    ∃ k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) U,
      (∀ p v w,k.inner p v w=(‖X p‖^2)⁻¹*(localPullMetric g i loc).inner p v w) ∧
      ∀ (p:U) (R:ℝ),0≤R → ‖X p‖*Real.exp R<t → IsCompact {q|riemannianEDistOf k p q≤ENNReal.ofReal R} := by
  let U:=puncturedSpatialComponent P sm.continuous b t c
  let i:U→M:=Subtype.val
  let loc:=isLocalDiffeomorph_subtype_val (I:=𝓘(ℝ,ℂ)) U
  let X:U→E3:=fun p=>P (i p)-b
  let _:PreconnectedSpace U:=Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  have sx:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X:=(sm.comp loc.contMDiff).sub contMDiff_const
  have pos (q:U):P (i q)∈ball b t \ {b}:=connectedComponentIn_subset (P ⁻¹' (ball b t \ {b})) c q.property
  have nz(q:U):X q≠0:=sub_ne_zero.mpr (pos q).2
  have bd(q:U):‖X q‖≤(⟨t,tp.le⟩:ℝ≥0):=by
    change ‖P (i q)-b‖≤t
    simpa only [mem_ball,dist_eq_norm] using (show dist (P (i q)) b<t from (pos q).1).le
  have actual (q:U) (v:TangentSpace 𝓘(ℝ,ℂ) q):(localPullMetric g i loc).inner q v v=‖mvfderiv 𝓘(ℝ,ℂ) X q v‖^2:=by
    have d:mvfderiv 𝓘(ℝ,ℂ) X q=mvfderiv 𝓘(ℝ,ℂ) (P ∘ i) q:=by
      change mvfderiv 𝓘(ℝ,ℂ) ((P ∘ i)-(fun _=>b)) q=_
      rw [mvfderiv_sub (((sm.comp loc.contMDiff) q).mdifferentiableAt (by simp)) mdifferentiableAt_const,mvfderiv_const,sub_zero]
    rw [localPullMetric_inner,ind,d]
    rw [mvfderiv_comp q ((sm _).mdifferentiableAt (by simp)) ((loc.contMDiff q).mdifferentiableAt (by simp))]
    rfl
  obtain ⟨k,form,speed,lip⟩:=radial_metric_on_bounded_physical_part g i loc X sx nz ⟨t,tp.le⟩ bd actual
  try dsimp only
  intro extn
  refine ⟨k,form,?_⟩
  let _:=intrinsicSurfaceMetric g
  intro p R nn room
  apply compact_radial_ball_before_outer_boundary k i Topology.IsEmbedding.subtypeVal X (sx.of_le (by simp)) nz speed lip t _ p nn room
  intro u cu z zn sz cv
  have id(q:U):P (i q)=X q+b:=by dsimp [X];abel
  have vv:Tendsto (P ∘ i ∘ u) atTop (𝓝 (z+b)):=by
    exact (cv.add_const b).congr (fun n=>(id (u n)).symm)
  have hit:z+b∈ball b t:=by simpa only [mem_ball,dist_eq_norm,add_sub_cancel_right] using sz
  obtain ⟨q,cq,eq⟩:=extn u cu _ hit (by simpa using zn) vv
  have qc:q∈closure (U:Set M):=isClosed_closure.mem_of_tendsto cq (.of_forall (fun n=>subset_closure (u n).property))
  have inV:q∈P ⁻¹' (ball b t \ {b}):=by rw [mem_preimage,eq];exact ⟨hit,by simpa using zn⟩
  exact ⟨⟨q,component_contains_relative_closure_point qc inV⟩,cq⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.punctured_spatial_component_has_compact_radial_balls
