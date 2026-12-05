import TwoAxisHelicoid.PaperEveryMeromorphicHeightDirectionOfAnOriginalTwoAxisPunctureIsOneOfTheThreeCoordinateLines
import TwoAxisHelicoid.PaperMeromorphicityOfActualScalarDifferentialsIsPreservedByAnAntiholomorphicGermOfPhysicalReflection
import TwoAxisHelicoid.HolomorphicEndCoordinateGerm
import TwoAxisHelicoid.HolomorphicImmersionCoordinateChange
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex Matrix
open scoped Topology ComplexConjugate Manifold ContDiff Matrix
/-- In an arbitrary maximal chart, the measured directional differential
reconstructs the derivative of the actual scalar projection. -/
theorem the_actual_directional_hodge_height_reconstructs_the_physical_projection_derivative
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S):
    letI:=S
    ∀(E:PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ∀a:E3,∀ᶠ z in 𝓝[≠](0:ℂ),HasFDerivAt (fun w=>WithLp.ofLp a ⬝ᵥ WithLp.ofLp (E.coord.symm w:E3))
      (realCoefficientDerivative (paperChartDirectionalHeight N E.coord a z)) z:=by
  let _:=S
  let _:=hS.1
  intro E he a
  let X:=fun q:M=>WithLp.ofLp (q:E3)
  have charts:∀e∈atlas ℂ M,HarmonicImmersionChart X e:=by
    intro c hc w hw
    obtain ⟨reg,harm⟩:=paper_induced_atlas_harmonic hm hS normal.continuous normal.unit c hc
    exact ⟨fun k=>(harm w hw).1.comp_CLM (ContinuousLinearMap.proj k),(harm w hw).2,(reg w hw).2⟩
  have target:∀ᶠ z in 𝓝[≠](0:ℂ),z∈E.coord.target:=by
    rw [E.target_eq];exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  filter_upwards [target] with z hz
  have r:=(harmonic_immersion_chart_maximal charts he z hz).1
  rw [paper_chart_directional_height_actual hm hS normal.continuous normal.unit E.coord he z hz a]
  apply the_actual_directional_cartesian_projection_has_real_derivative_of_its_measured_null_coefficient (Y:=X ∘ E.coord.symm)
  exact (analyticAt_pi_iff.mpr (fun j=>_root_.HarmonicAt.analyticAt (r j))).differentiableAt

/-- The meromorphic order of the actual directional Hodge differential
passes between genuine conformal end charts, with its Jacobian. -/
theorem the_meromorphic_order_of_any_genuine_directional_height_is_invariant_under_change_of_puncture
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S):
    letI:=S
    ∀(D E:PuncturedComplexEnd M),D.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
      E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M → ∀a:E3,MeromorphicAt (paperChartDirectionalHeight N E.coord a) 0 →
      MeromorphicAt (paperChartDirectionalHeight N D.coord a) 0 ∧
        meromorphicOrderAt (paperChartDirectionalHeight N D.coord a) 0=meromorphicOrderAt (paperChartDirectionalHeight N E.coord a) 0:=by
  let _:=S
  let _:=hS.1
  intro D E hd he a me
  obtain ⟨k,ak,k0,dk,hit⟩:=holomorphic_end_coordinate_germ D E hd he
  have kt:Tendsto k (𝓝[≠](0:ℂ)) (𝓝[≠]0):=by simpa only [k0] using ak.differentiableAt.hasDerivAt.tendsto_nhdsNE dk
  let H:=fun (T:PuncturedComplexEnd M) (w:ℂ)=>WithLp.ofLp a ⬝ᵥ WithLp.ofLp (T.coord.symm w:E3)
  let f:=fun T:PuncturedComplexEnd M=>paperChartDirectionalHeight N T.coord a
  have same:∀ᶠ z in 𝓝[≠](0:ℂ),H E (k z)=H D z:=hit.mono fun z hz=>congrArg (fun q:M=>WithLp.ofLp a ⬝ᵥ WithLp.ofLp (q:E3)) hz.2
  have derivD:=the_actual_directional_hodge_height_reconstructs_the_physical_projection_derivative hm normal hS D hd a
  have derivE:=the_actual_directional_hodge_height_reconstructs_the_physical_projection_derivative hm normal hS E he a
  have rel:f D=ᶠ[𝓝[≠](0:ℂ)] fun z=>deriv k z*f E (k z):=by
    filter_upwards [derivD,kt.eventually derivE,punctured_germ_eventually_local same,
      ak.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z dD dE loc ka
    have left:=dE.comp z (ka.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
    have eq:=dD.unique (left.congr_of_eventuallyEq loc.symm)
    apply realCoefficientDerivative_injective
    rw [eq]
    ext w
    change ((w*deriv k z)*f E (k z)).re=(w*(deriv k z*f E (k z))).re
    rw [mul_assoc]
  have ans:=meromorphic_oneForm_order_change ak dk (show MeromorphicAt (f E) (k 0) from k0.symm ▸ me) rel
  simpa only [k0] using ans
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_directional_hodge_height_reconstructs_the_physical_projection_derivative
#print axioms TwoAxisHelicoid.Paper.the_meromorphic_order_of_any_genuine_directional_height_is_invariant_under_change_of_puncture
