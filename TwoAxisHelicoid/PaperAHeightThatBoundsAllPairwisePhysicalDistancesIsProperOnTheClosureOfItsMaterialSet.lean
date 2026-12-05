import TwoAxisHelicoid.PaperNoncentralSingularHeightsUniformlyBoundEveryPairOfSpatialSingularPointsOnAllOriginalBlowdowns
import Mathlib.Topology.MetricSpace.Antilipschitz

set_option maxHeartbeats 800000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem a_uniformly_continuous_height_bounding_pairwise_distances_is_a_proper_closed_embedding_on_the_entire_closure
    (D₀:Set E3)(h:E3→ℝ)(hc:UniformContinuous h)(C:ℝ)(cp:0<C)
    (bound:∀x∈D₀,∀y∈D₀,dist x y≤C*|h x-h y|):
    let D:=closure D₀
    (∀x∈D,∀y∈D,dist x y≤C*|h x-h y|) ∧
      IsClosedEmbedding (fun x:D=>h x) ∧ IsProperMap (fun x:D=>h x) ∧ IsClosed (h '' D) := by
  intro D
  let F:=fun v:E3×E3=>dist v.1 v.2
  let G:=fun v:E3×E3=>C*|h v.1-h v.2|
  have cl:IsClosed {v | F v≤G v}:=isClosed_le (continuous_fst.dist continuous_snd)
    (continuous_const.mul (((hc.continuous.comp continuous_fst).sub (hc.continuous.comp continuous_snd)).abs))
  have both:closure (D₀ ×ˢ D₀)⊆{v | F v≤G v}:=closure_minimal (fun v hv=>bound v.1 hv.1 v.2 hv.2) cl
  have bounds(x:E3)(hx:x∈D)(y:E3)(hy:y∈D):dist x y≤C*|h x-h y|:=by
    apply both (a:=(x,y))
    rw [closure_prod_eq]
    exact ⟨hx,hy⟩
  let _:CompleteSpace D:=isClosed_closure.completeSpace_coe
  let k:NNReal:=⟨C,cp.le⟩
  let f:D→ℝ:=fun x=>h x
  have anti:AntilipschitzWith k f:=AntilipschitzWith.of_le_mul_dist (fun x y=>by
    change dist (x:E3) (y:E3)≤C*dist (h x) (h y)
    rw [Real.dist_eq]
    exact bounds x x.2 y y.2)
  have uc:UniformContinuous f:=hc.comp uniformContinuous_subtype_val
  have eh:=anti.isClosedEmbedding uc
  refine ⟨bounds,eh,eh.isProperMap,?_⟩
  have eq:range f=h '' D:=by
    ext t
    constructor
    · rintro ⟨x,rfl⟩;exact ⟨x,x.2,rfl⟩
    · rintro ⟨x,inD,rfl⟩;exact ⟨⟨x,inD⟩,rfl⟩
  exact eq ▸ eh.isClosed_range
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_uniformly_continuous_height_bounding_pairwise_distances_is_a_proper_closed_embedding_on_the_entire_closure
