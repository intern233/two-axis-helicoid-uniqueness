import TwoAxisHelicoid.PaperRegularBallComponentsRetainAngle
import Mathlib.Topology.Connected.Clopen
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
open scoped Topology
/-- If spatially close material samples have one asymptotic label in a
fixed-radius neighborhood of each point, a label given at one end propagates
through a connected limit set to every sample over its other end. -/
theorem locally_collapsing_material_labels_propagate_on_connected_set
    {I P X Y:Type*}[PseudoMetricSpace X][PseudoMetricSpace Y]
    (l:Filter I)(Z:I→P→X)(g:P→Y){K:Set X}(connected:IsPreconnected K)
    (realize:∀x:K,∃p:I→P,Tendsto (fun i=>Z i (p i)) l (𝓝 (x:X)))
    (collapse:∀x∈K,∃ρ>0,∀ε>0,∀ᶠ i in l,∀p q:P,dist (Z i p) x<ρ→dist (Z i q) x<ρ→dist (g p) (g q)<ε)
    {x y:X}(hx:x∈K)(hy:y∈K){p q:I→P}
    (px:Tendsto (fun i=>Z i (p i)) l (𝓝 x))(qy:Tendsto (fun i=>Z i (q i)) l (𝓝 y))
    {u:Y}(u0:Tendsto (fun i=>g (p i)) l (𝓝 u)):
    Tendsto (fun i=>g (q i)) l (𝓝 u):=by
  choose samples conv using realize
  let _:PreconnectedSpace K:=isPreconnected_iff_preconnectedSpace.mp connected
  let T:Set K:={v|Tendsto (fun i=>g (samples v i)) l (𝓝 u)}
  have transfer (c:X)(ρ:ℝ)
      (small:∀ε>0,∀ᶠ i in l,∀a b:P,dist (Z i a) c<ρ→dist (Z i b) c<ρ→dist (g a) (g b)<ε)
      {f h:I→P}(nf:∀ᶠ i in l,dist (Z i (f i)) c<ρ)(nh:∀ᶠ i in l,dist (Z i (h i)) c<ρ)
      (f0:Tendsto (fun i=>g (f i)) l (𝓝 u)):
      Tendsto (fun i=>g (h i)) l (𝓝 u):=by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [small (ε/2) (half_pos ep),nf,nh,Metric.tendsto_nhds.mp f0 (ε/2) (half_pos ep)] with i osc hf hh hu
    exact (dist_triangle (g (h i)) (g (f i)) u).trans_lt (by linarith [osc (h i) (f i) hh hf])
  have constant(v:K):∀ᶠ w in 𝓝 v,w∈T↔v∈T:=by
    obtain ⟨ρ,rp,osc⟩:=collapse v v.property
    have near := (continuous_subtype_val.continuousAt (x:=v)).eventually (ball_mem_nhds (v:X) rp)
    filter_upwards [near] with w hw
    have nw:= (conv w).eventually (isOpen_ball.mem_nhds hw)
    have nv:=(conv v).eventually (ball_mem_nhds (v:X) rp)
    exact ⟨transfer v ρ osc nw nv,transfer v ρ osc nv nw⟩
  have cl:IsClopen T:=by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun v hv=>(constant v).mono fun _w hw hwT=>hv (hw.mp hwT)
    · exact isOpen_iff_mem_nhds.mpr fun v hv=>(constant v).mono fun _w hw=>hw.mpr hv
  have xx: (⟨x,hx⟩:K)∈T:=by
    obtain ⟨ρ,rp,osc⟩:=collapse x hx
    exact transfer x ρ osc (px.eventually (ball_mem_nhds x rp))
      ((conv ⟨x,hx⟩).eventually (ball_mem_nhds x rp)) u0
  have yy:(⟨y,hy⟩:K)∈T:=cl.eq_univ ⟨_,xx⟩ ▸ Set.mem_univ _
  obtain ⟨ρ,rp,osc⟩:=collapse y hy
  exact transfer y ρ osc ((conv ⟨y,hy⟩).eventually (ball_mem_nhds y rp))
    (qy.eventually (ball_mem_nhds y rp)) yy
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.locally_collapsing_material_labels_propagate_on_connected_set
