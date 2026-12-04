import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformConvergence

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Uniformity Topology

/-- A compact range of limiting jets suffices for continuous
postcomposition in arbitrary uniform spaces. -/
theorem compact_uniform_postcomposition_at_limit_jets
    {ι X V W:Type*} [TopologicalSpace X] [UniformSpace V] [UniformSpace W]
    (l:Filter ι) {K:Set X} (kc:IsCompact K) {u:ι→X→V} {v:X→V}
    (conv:TendstoUniformlyOn u v l K) (cv:ContinuousOn v K)
    (f:V→W) (cf:∀ x∈K,ContinuousAt f (v x)) :
    TendstoUniformlyOn (fun j=>f ∘ u j) (f ∘ v) l K := by
  intro r hr
  have C: IsCompact (v '' K):=kc.image_of_continuousOn cv
  have unif:=C.uniformContinuousAt_of_continuousAt f (fun _ ⟨x,hx,eq⟩=>eq ▸ cf x hx) hr
  filter_upwards [conv _ unif] with j hj x hx
  exact hj x hx ⟨x,hx,rfl⟩

/-- Simultaneous uniform convergence of two fields along one fixed
index filter; neither field needs to be metric-valued. -/
theorem same_filter_uniform_product
    {ι X V W:Type*} [UniformSpace V] [UniformSpace W] {l:Filter ι} {K:Set X}
    {a:ι→X→V} {b:ι→X→W} {A:X→V} {B:X→W}
    (ac:TendstoUniformlyOn a A l K) (bc:TendstoUniformlyOn b B l K) :
    TendstoUniformlyOn (fun i x=>(a i x,b i x)) (fun x=>(A x,B x)) l K := by
  have diag:Tendsto (fun i:ι=>(i,i)) l (l×ˢl):=tendsto_id.prodMk tendsto_id
  intro r hr
  exact diag ((ac.prodMk bc) r hr)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_uniform_postcomposition_at_limit_jets
#print axioms TwoAxisHelicoid.Paper.same_filter_uniform_product
