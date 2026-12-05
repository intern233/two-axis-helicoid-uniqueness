import TwoAxisHelicoid.PaperMeromorphicityOfActualScalarDifferentialsIsPreservedByAnAntiholomorphicGermOfPhysicalReflection
import TwoAxisHelicoid.PaperAnyTwoGenuinelyMeromorphicHeightDirectionsOfAnOriginalTwoAxisSurfaceAreParallel
import TwoAxisHelicoid.PaperInducedSchwarz
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex Matrix
open scoped Topology ComplexConjugate Manifold ContDiff Matrix
/-- Each true Schwarz action on the original material preserves the
set of height directions with meromorphic differential at its puncture. -/
theorem the_meromorphic_height_directions_of_any_two_axis_original_are_preserved_by_both_physical_half_turns
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(ax:x1Axis⊆M)(az:x3Axis⊆M):
    letI:=S
    ∀(E:PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ∀a:E3,MeromorphicAt (paperChartDirectionalHeight N E.coord a) 0 →
    MeromorphicAt (paperChartDirectionalHeight N E.coord (coordinateToEuclidean (halfTurnX (WithLp.ofLp a)))) 0 ∧
    MeromorphicAt (paperChartDirectionalHeight N E.coord (coordinateToEuclidean (halfTurnZ (WithLp.ofLp a)))) 0:=by
  let _:=S
  let _:=hS.1
  intro E he a mer
  let X:=fun q:M=>WithLp.ofLp (q:E3)
  let Y:=X ∘ E.coord.symm
  let h:=fun (d:E3) (z:ℂ)=>WithLp.ofLp d ⬝ᵥ Y z
  have charts:∀e∈atlas ℂ M,HarmonicImmersionChart X e:=by
    intro c hc w hw
    obtain ⟨reg,harm⟩:=paper_induced_atlas_harmonic hm hS normal.continuous normal.unit c hc
    exact ⟨fun k=>(harm w hw).1.comp_CLM (ContinuousLinearMap.proj k),(harm w hw).2,(reg w hw).2⟩
  have target:∀ᶠ z in 𝓝[≠](0:ℂ),z∈E.coord.target:=by
    rw [E.target_eq];exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  have dh(d:E3):∀ᶠ z in 𝓝[≠](0:ℂ),HasFDerivAt (h d) (realCoefficientDerivative (paperChartDirectionalHeight N E.coord d z)) z:=by
    filter_upwards [target] with z hz
    have r:=(harmonic_immersion_chart_maximal charts he z hz).1
    rw [paper_chart_directional_height_actual hm hS normal.continuous normal.unit E.coord he z hz d]
    apply the_actual_directional_cartesian_projection_has_real_derivative_of_its_measured_null_coefficient
    exact (analyticAt_pi_iff.mpr (fun j=>_root_.HarmonicAt.analyticAt (r j))).differentiableAt
  obtain ⟨f,g,af,ag,ifx,ig,xr,zr,_⟩:=paper_induced_schwarz hm hS normal.continuous normal.unit ax az
  have transfer(d:E3)(F:M≃ₜM)(anti:AntiholomorphicInSurfaceCharts F)(inv:Involutive F)
      (swap:∀q:M,WithLp.ofLp a ⬝ᵥ X (F q)=WithLp.ofLp d ⬝ᵥ X q):
      MeromorphicAt (paperChartDirectionalHeight N E.coord d) 0:=by
    obtain ⟨k,ak,k0,dk,hit⟩:=antiholomorphic_involution_at_puncture E F inv (anti _ _ he he)
    have kt:Tendsto k (𝓝[≠](0:ℂ)) (𝓝[≠]0):=by simpa only [k0] using ak.differentiableAt.hasDerivAt.tendsto_nhdsNE dk
    apply a_genuine_antiholomorphic_puncture_symmetry_carries_meromorphy_between_measured_real_height_differentials
      ak k0 kt (dh a) (dh d) _ mer
    filter_upwards [hit] with z hz
    change WithLp.ofLp a ⬝ᵥ X (E.coord.symm (k z))=WithLp.ofLp d ⬝ᵥ X (E.coord.symm (conj z))
    rw [hz.2,swap]
  constructor
  · apply transfer _ f af ifx
    intro q
    change WithLp.ofLp a ⬝ᵥ WithLp.ofLp (f q:E3)=halfTurnX (WithLp.ofLp a) ⬝ᵥ WithLp.ofLp (q:E3)
    rw [xr]
    rw [vec3_dotProduct,vec3_dotProduct]
    change a 0*(q:E3) 0+a 1*(-(q:E3) 1)+a 2*(-(q:E3) 2)=a 0*(q:E3) 0+(-a 1)*(q:E3) 1+(-a 2)*(q:E3) 2
    ring
  · apply transfer _ g ag ig
    intro q
    change WithLp.ofLp a ⬝ᵥ WithLp.ofLp (g q:E3)=halfTurnZ (WithLp.ofLp a) ⬝ᵥ WithLp.ofLp (q:E3)
    rw [zr]
    rw [vec3_dotProduct,vec3_dotProduct]
    change a 0*(-(q:E3) 0)+a 1*(-(q:E3) 1)+a 2*(q:E3) 2=(-a 0)*(q:E3) 0+(-a 1)*(q:E3) 1+a 2*(q:E3) 2
    ring

/-- In any actual filled chart of an original surface, a meromorphic
height direction is supported on a single Cartesian coordinate. -/
theorem any_meromorphic_height_of_an_original_two_axis_surface_is_supported_on_a_single_coordinate
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(ax:x1Axis⊆M)(az:x3Axis⊆M):
    letI:=S
    ∀(E:PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ∀a:E3,MeromorphicAt (paperChartDirectionalHeight N E.coord a) 0 →
      (a 1=0 ∧ a 2=0) ∨ (a 0=0 ∧ a 2=0) ∨ (a 0=0 ∧ a 1=0):=by
  let _:=S
  let _:=hS.1
  intro E he a mer
  obtain ⟨mx,mz⟩:=the_meromorphic_height_directions_of_any_two_axis_original_are_preserved_by_both_physical_half_turns hm normal hS ax az E he a mer
  have hx:=two_actual_meromorphic_height_directions_on_any_two_axis_original_have_zero_cross_product hm normal hS ax az E he _ _ mer mx
  have hz:=two_actual_meromorphic_height_directions_on_any_two_axis_original_have_zero_cross_product hm normal hS ax az E he _ _ mer mz
  have zeroij {u v:ℝ}(eq:u*(-v)-v*u=0):u=0 ∨ v=0:=by
    have prod:u*v=0:=by linarith only [show u*(-v)-v*u= -(2*(u*v)) by ring,eq]
    exact mul_eq_zero.mp prod
  have p01:a 0=0 ∨ a 1=0:=zeroij (congrArg (fun d:E3=>d 2) hx)
  have p12:a 1=0 ∨ a 2=0:=by
    apply zeroij
    have eq:=congrArg (fun d:E3=>d 0) hz
    change a 1*a 2-a 2*(-a 1)=0 at eq
    linarith only [show a 1*(-a 2)-a 2*a 1= -(a 1*a 2-a 2*(-a 1)) by ring,eq]
  have p02:a 0=0 ∨ a 2=0:=by
    apply zeroij
    have eq:=congrArg (fun d:E3=>d 1) hx
    change a 2*a 0-a 0*(-a 2)=0 at eq
    linarith only [show a 0*(-a 2)-a 2*a 0= -(a 2*a 0-a 0*(-a 2)) by ring,eq]
  tauto
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_meromorphic_height_directions_of_any_two_axis_original_are_preserved_by_both_physical_half_turns
#print axioms TwoAxisHelicoid.Paper.any_meromorphic_height_of_an_original_two_axis_surface_is_supported_on_a_single_coordinate
