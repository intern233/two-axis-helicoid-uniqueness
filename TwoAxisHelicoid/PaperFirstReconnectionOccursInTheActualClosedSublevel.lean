import TwoAxisHelicoid.PaperConnectedSupportCompactLimit
import TwoAxisHelicoid.PaperExhaustionByDistinguishedBallComponents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology

/-- Connectedness at all strictly larger radii passes to the actual closed
critical sublevel. The approaching compact bridges may have arbitrarily
large length. -/
theorem original_points_connected_in_closed_sublevel_of_connections_above
    {M:Type*}[TopologicalSpace M][T4Space M](ρ:M→ℝ)(ct:Continuous ρ)(x y:M){c:ℝ}
    (compact:IsCompact {z|ρ z≤c+1})(xx:ρ x≤c)(yy:ρ y≤c)
    (above:∀r:ℝ,c<r→y∈connectedComponentIn {z|ρ z<r} x):
    y∈connectedComponentIn {z|ρ z≤c} x:=by
  classical
  let δ:=fun i:ℕ=>1/((i:ℝ)+1)
  have dp(i):0<δ i:=by dsimp [δ];positivity
  have d1(i):δ i≤1:=by
    dsimp [δ]
    exact (div_le_one (by positivity)).mpr (by linarith only [Nat.cast_nonneg (α:=ℝ) i])
  have dz:Tendsto δ atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  let L:Set M:={z|ρ z≤c}
  let K:Set M:={z|ρ z≤c+1}
  let F:=fun (i:ℕ)(z:M)=>if ρ z<c+δ i then z else x
  have outside(z:M)(oz:z∉L):∃V∈𝓝 z,∀ᶠ i:ℕ in atTop,∀q:M,F i q∉V:=by
    have gt:c<ρ z:=lt_of_not_ge oz
    let mid:=(c+ρ z)/2
    have lo:c< mid:=by dsimp [mid];linarith
    have hi:mid<ρ z:=by dsimp [mid];linarith
    refine ⟨{v|mid<ρ v},(isOpen_lt continuous_const ct).mem_nhds hi,?_⟩
    filter_upwards [dz.eventually_lt_const (sub_pos.mpr lo)] with i small q
    change ¬mid<ρ (if ρ q<c+δ i then q else x)
    split_ifs with inside <;> linarith only [inside,small,xx,lo]
  have close:IsClosed L:=isClosed_le ct continuous_const
  have eq:K∩L=L:=inter_eq_right.mpr (fun z hz=>show ρ z≤c+1 by linarith only [show ρ z≤c from hz])
  change y∈connectedComponentIn L x
  rw [←eq]
  apply connected_component_of_confined_surface_bridges F L close outside compact
    ⟨show ρ x≤c+1 by linarith,xx⟩ ⟨show ρ y≤c+1 by linarith,yy⟩
  intro U u V v
  apply Eventually.frequently
  apply Eventually.of_forall
  intro i
  let W:Set M:={z|ρ z<c+δ i}
  let Q:=connectedComponentIn W x
  have init:x∈Q:=mem_connectedComponentIn (show ρ x<c+δ i by linarith only [xx,dp i])
  have last:y∈Q:=above _ (lt_add_of_pos_right _ (dp i))
  refine ⟨Q,isPreconnected_connectedComponentIn,?_,⟨x,init,mem_of_mem_nhds u⟩,⟨y,last,mem_of_mem_nhds v⟩⟩
  intro z hz
  have small:ρ z<c+δ i:=connectedComponentIn_subset W x hz
  exact ⟨show ρ z≤c+1 by linarith only [small,d1 i],⟨z,by simp [F,small]⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_points_connected_in_closed_sublevel_of_connections_above

