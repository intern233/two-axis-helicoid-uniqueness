import TwoAxisHelicoid.PaperPositiveHeightMaterialSamplesJoinTheirActualAxisAtTheSameBlowdownHeightInTheTrueUpperHalfspace
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology

/-- If material points in every positive cone attach to the actual axis
inside a proportional upper halfspace, every other fixed upper branch
flattens positionally towards the equator. The estimate is uniform on
its whole material range, including any specified closed subbranch. -/
theorem all_points_of_an_extra_upper_height_branch_have_uniformly_sublinear_height
    {Q:Type*}[TopologicalSpace Q] (X:Q→E3)(h:Q→ℝ)(b:ℝ→Q)
    (attach:∀κ>0,∃R>0,∀p:Q,R≤‖X p‖→κ*‖X p‖≤h p→p∈connectedComponentIn {v:Q|(κ/2)*‖X p‖<h v} (b (h p)))
    {B:ℝ}{V:Set Q}(nonneg:∀p∈V,0≤h p)
    (apart:∀p∈V,p∉connectedComponentIn {v:Q|B<h v} (b (h p))):
    ∀ε>0,∃R>0,∀p∈V,R≤‖X p‖→|h p|<ε*‖X p‖:=by
  intro ε ep
  obtain ⟨R,rp,joined⟩:=attach ε ep
  let D:=(|B|+1)/(ε/2)
  have dp:0<D:=div_pos (by positivity) (half_pos ep)
  refine ⟨max R D,rp.trans_le (le_max_left _ _),?_⟩
  intro p inV far
  rw [abs_of_nonneg (nonneg p inV)]
  by_contra! large
  have same:=joined p ((le_max_left _ _).trans far) large
  have lb:D≤‖X p‖:=(le_max_right _ _).trans far
  have high:B<(ε/2)*‖X p‖:=by
    have sq:|B|+1≤‖X p‖*(ε/2):=(div_le_iff₀ (half_pos ep)).mp lb
    linarith only [sq,le_abs_self B,mul_comm ‖X p‖ (ε/2)]
  exact apart p inV (connectedComponentIn_mono _ (show {v:Q|(ε/2)*‖X p‖<h v}⊆{v:Q|B<h v} from fun _ hv=>high.trans hv) same)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_points_of_an_extra_upper_height_branch_have_uniformly_sublinear_height
