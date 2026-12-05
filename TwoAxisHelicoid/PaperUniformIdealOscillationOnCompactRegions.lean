import TwoAxisHelicoid.PaperRegularBallComponentsRetainAngle
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology
open scoped Topology
/-- Compactness gives one fixed physical component radius all across a compact
regular region, independently of the later requested angular separation. -/
theorem compact_regular_region_has_uniform_component_oscillation
    {Y:Type*} [TopologicalSpace Y] {ι:Type*} (l:Filter ι) (Z:ι→Y→E3) (d:Y→ℂ)
    {K:Set E3} (compact:IsCompact K)
    (pointwise:∀x∈K,∃r:ℝ,0<r ∧ ∀ε:ℝ,0<ε→∀ᶠ i in l,
      ∀p:Y,dist (Z i p) x<r→∀q∈connectedComponentIn ((Z i) ⁻¹' ball x (2*r)) p,dist (d q) (d p)<ε):
    ∃δ:ℝ,0<δ ∧ ∀ε:ℝ,0<ε→∀ᶠ i in l,∀p:Y,Z i p∈K→
      ∀q∈connectedComponentIn ((Z i) ⁻¹' ball (Z i p) δ) p,dist (d q) (d p)<ε:=by
  classical
  choose r rp control using fun x:K=>pointwise x x.property
  let U(x:K):=ball (x:E3) (r x/2)
  obtain ⟨F,cover⟩:=compact.elim_finite_subcover U (fun _=>isOpen_ball)
    (fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (half_pos (rp _))⟩)
  have room:∀ᶠ δ:ℝ in 𝓝[>] 0,∀x∈F,δ<r x:=
    (F.eventually_all).mpr (fun x _=>(tendsto_nhdsWithin_of_tendsto_nhds (f:=id) (s:=Ioi (0:ℝ)) tendsto_id).eventually_lt_const (rp x))
  obtain ⟨δ,dp,fit⟩:=((show ∀ᶠ v:ℝ in 𝓝[>] 0,0<v from self_mem_nhdsWithin).and room).exists
  refine ⟨δ,dp,?_⟩
  intro ε ep
  have all:∀ᶠ i in l,∀x∈F,∀p:Y,dist (Z i p) (x:E3)<r x→∀q∈connectedComponentIn ((Z i) ⁻¹' ball (x:E3) (2*r x)) p,dist (d q) (d p)<ε:=
    (F.eventually_all).mpr (fun x _=>control x ε ep)
  filter_upwards [all] with i h
  intro p hp q hq
  obtain ⟨x,xf,near⟩:=mem_iUnion₂.mp (cover hp)
  have np:dist (Z i p) (x:E3)<r x/2:=near
  apply h x xf p (by linarith [rp x]) q
  apply connectedComponentIn_mono p _ hq
  intro w hw
  have small:dist (Z i w) (Z i p)<δ:=hw
  exact mem_ball.mpr (by linarith [dist_triangle (Z i w) (Z i p) x,fit x xf,rp x])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_regular_region_has_uniform_component_oscillation
