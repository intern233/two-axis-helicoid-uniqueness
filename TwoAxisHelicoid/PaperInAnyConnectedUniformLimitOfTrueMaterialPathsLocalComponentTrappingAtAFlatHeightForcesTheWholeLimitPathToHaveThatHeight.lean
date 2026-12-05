import TwoAxisHelicoid.PaperOneTruePlanarGermInARegularWindowOfATranslatedSequenceConfinesTheWholeOriginalSpatialBallComponentOfEveryMarkConvergingToItToVanishingHeight
import Mathlib.Topology.Connected.LocallyConnected
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- A compact-parameter limiting path can meet a planar level and leave it
only where the material component trapping that level fails. Uniform
convergence and local connectivity of the parameter space suffice. -/
theorem local_original_component_trapping_preserves_one_height_along_a_connected_uniform_limit_of_true_material_maps
    {M J:Type*}[TopologicalSpace M][TopologicalSpace J][LocallyConnectedSpace J][PreconnectedSpace J]
    (Z:ℕ→M→E3)(γ:ℕ→C(J,M))(l:Ultrafilter ℕ)(g:C(J,E3))
    (cv:TendstoUniformly (fun i=>Z i ∘ γ i) g (l:Filter ℕ))
    (H:E3→ℝ)(hc:Continuous H)(h:ℝ)
    (trap:∀u:J,H (g u)=h→∃ρ>0,∀ε>0,∀ᶠ i in (l:Filter ℕ),
      ∀z∈connectedComponentIn ((Z i) ⁻¹' ball (Z i (γ i u)) ρ) (γ i u),|H (Z i z)-h|<ε)
    {u:J}(atH:H (g u)=h):∀v:J,H (g v)=h := by
  let A: Set J:={v|H (g v)=h}
  have closed:IsClosed A:=isClosed_eq (hc.comp g.continuous) continuous_const
  have op:IsOpen A:=by
    apply isOpen_iff_mem_nhds.mpr
    intro v level
    obtain ⟨ρ,rp,sealed⟩:=trap v level
    have rad:0<ρ/4:=by positivity
    have window:g ⁻¹' ball (g v) (ρ/4)∈𝓝 v:=g.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ rad)
    obtain ⟨V,nv,connected,localV⟩:=locallyConnectedSpace_iff_connected_subsets.mp (inferInstance:LocallyConnectedSpace J) v _ window
    apply mem_of_superset nv
    intro w inV
    have limit:Tendsto (fun i=>H (Z i (γ i w))) (l:Filter ℕ) (𝓝 h):=by
      apply Metric.tendsto_nhds.mpr
      intro ε ep
      filter_upwards [Metric.tendstoUniformly_iff.mp cv (ρ/4) rad,sealed ε ep] with i near bound
      let W: Set M:=(Z i) ⁻¹' ball (Z i (γ i v)) ρ
      have into:γ i '' V⊆W:=by
        rintro _ ⟨z,zv,rfl⟩
        have dz:dist (Z i (γ i z)) (g z)<ρ/4:=by simpa only [Function.comp_apply,dist_comm] using near z
        have dv:dist (g v) (Z i (γ i v))<ρ/4:=near v
        have inBall:dist (g z) (g v)<ρ/4:=localV zv
        apply mem_ball.mpr
        linarith only [dist_triangle (Z i (γ i z)) (g z) (Z i (γ i v)),dist_triangle (g z) (g v) (Z i (γ i v)),dz,dv,inBall,rp]
      have inc:γ i '' V⊆connectedComponentIn W (γ i v):=(connected.image _ (γ i).continuous.continuousOn).subset_connectedComponentIn ⟨v,mem_of_mem_nhds nv,rfl⟩ into
      exact (Real.dist_eq _ _).trans_lt (bound _ (inc (mem_image_of_mem _ inV)))
    exact tendsto_nhds_unique (hc.continuousAt.tendsto.comp (cv.tendsto_at w)) limit
  exact Set.eq_univ_iff_forall.mp (IsClopen.eq_univ ⟨closed,op⟩ ⟨u,atH⟩)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.local_original_component_trapping_preserves_one_height_along_a_connected_uniform_limit_of_true_material_maps
