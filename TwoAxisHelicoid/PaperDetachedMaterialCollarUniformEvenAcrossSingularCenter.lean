import TwoAxisHelicoid.PaperExhaustionByDistinguishedBallComponents
import TwoAxisHelicoid.PaperAllMaterialDisksRetainIdealAngle
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology

/-- Detachment from the expanding original genus component guarantees
uniform escape through the actual round collar even at points whose
normalized positions converge to the raw singular origin. -/
theorem all_detached_marks_lie_in_arbitrarily_thin_round_collars
    {M:Type*}[TopologicalSpace M][LocallyConnectedSpace M][PathConnectedSpace M]
    (X:M→E3)(xc:Continuous X)(core:M)(d:OpenPartialHomeomorph M ℂ)(compact:IsCompact d.sourceᶜ)
    {r R:ℝ}(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})(lim:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    {ι:Type*}{l:Filter ι}(a:ι→ℝ)(pos:∀i,0<a i)(shr:Tendsto a l (𝓝 0)){A δ:ℝ}(ap:0<A)(dp:0<δ):
    ∀ᶠ i in l,∀q:M,q∉connectedComponentIn ((fun p=>a i • X p) ⁻¹' ball 0 A) core→
      q∈d.source ∧ r<‖d q‖ ∧ ‖d q‖<r+δ:=by
  have tail:∀ᶠ p:M in cocompact M,p∈d.source ∧ ‖d p‖<r+δ:=by
    apply Filter.Eventually.and _ (lim.eventually_lt_const (by linarith))
    simpa using compact.compl_mem_cocompact
  obtain ⟨K,ck,inside⟩:=Filter.mem_cocompact.mp tail
  obtain ⟨B,bp,absorbs⟩:=compact_set_eventually_in_distinguished_ball_component X xc core ck
  have cv:Tendsto (fun i=>B*a i) l (𝓝 0):=by simpa only [mul_zero] using shr.const_mul B
  filter_upwards [cv.eventually_lt_const ap] with i narrow q detached
  have sub:X ⁻¹' ball 0 B ⊆ (fun p=>a i • X p) ⁻¹' ball 0 A:=by
    intro p hp
    apply mem_ball_zero_iff.mpr
    rw [norm_smul,Real.norm_of_nonneg (pos i).le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hp) (pos i)).trans (by simpa only [mul_comm] using narrow)
  have out:q∉K:=fun hk=>detached (connectedComponentIn_mono core sub (absorbs B le_rfl hk))
  obtain ⟨domain,upper⟩:=inside out
  have dz:=d.map_source domain
  rw [target] at dz
  exact ⟨domain,dz.1,upper⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_detached_marks_lie_in_arbitrarily_thin_round_collars

