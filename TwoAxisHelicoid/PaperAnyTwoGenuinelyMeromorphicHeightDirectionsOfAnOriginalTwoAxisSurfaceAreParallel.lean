import TwoAxisHelicoid.PaperTwoIndependentRealMeromorphicProjectionsForceAllCoefficientsOfAPuncturedNullCurveToBeMeromorphic
import TwoAxisHelicoid.PaperAtMostOneOfTheThreeOriginalCartesianWeierstrassDifferentialsCanBeMeromorphicAtATwoAxisPuncture
import TwoAxisHelicoid.PaperMeromorphicDirections
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace Complex Matrix
open scoped Topology RealInnerProductSpace Manifold ContDiff Matrix
/-- In every genuine coordinate of any original embedded two-axis
punctured torus, all directions whose measured Hodge-height form
extends meromorphically over the puncture are collinear. Neither
existence of such a direction nor its pole orders is presumed. -/
theorem two_actual_meromorphic_height_directions_on_any_two_axis_original_have_zero_cross_product
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(ax:x1Axis⊆M)(az:x3Axis⊆M):
    letI:=S
    ∀(E:PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ∀a b:E3,MeromorphicAt (paperChartDirectionalHeight N E.coord a) 0 →
      MeromorphicAt (paperChartDirectionalHeight N E.coord b) 0 → cross3 a b=0:=by
  let _:=S
  let _:=hS.1
  intro E he a b ma mb
  by_contra cross
  let Y:=(fun q:M=>WithLp.ofLp (q:E3)) ∘ E.coord.symm
  let P:=immersionComplexCoefficient Y
  have charts:∀e∈atlas ℂ M,HarmonicImmersionChart (fun q:M=>WithLp.ofLp (q:E3)) e:=by
    intro c hc w hw
    obtain ⟨reg,harm⟩:=paper_induced_atlas_harmonic hm hS normal.continuous normal.unit c hc
    exact ⟨fun k=>(harm w hw).1.comp_CLM (ContinuousLinearMap.proj k),(harm w hw).2,(reg w hw).2⟩
  have target:∀ᶠ z in 𝓝[≠](0:ℂ),z∈E.coord.target:=by
    rw [E.target_eq];exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  have reg:=target.mono fun z hz=>harmonic_immersion_chart_maximal charts he z hz
  have equal(d:E3):(paperChartDirectionalHeight N E.coord d)=ᶠ[𝓝[≠](0:ℂ)] (fun z=>(fun j=>(d j:ℂ)) ⬝ᵥ P z):=
    target.mono fun _ h=>paper_chart_directional_height_actual hm hS normal.continuous normal.unit E.coord he _ h d
  have ind:crossProduct (WithLp.ofLp a) (WithLp.ofLp b)≠0:=by
    intro h
    exact cross (by rw [cross3,h];rfl)
  have all:=two_independent_real_meromorphic_projections_of_a_holomorphic_null_curve_force_all_coordinates
    (P:=P) (reg.mono fun _ r j=>(scalarComplexCoefficient_analyticAt (r.1 j)).differentiableAt)
    (reg.mono fun _ r=>immersionComplexCoefficient_null r.2.1) (WithLp.ofLp a) (WithLp.ofLp b) ind
    (ma.congr (equal a)) (mb.congr (equal b))
  have wrong:=at_most_one_of_the_three_original_cartesian_weierstrass_differentials_is_meromorphic hm normal hS ax az
    E he 0 2 (all 0) (all 2)
  norm_num at wrong
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_actual_meromorphic_height_directions_on_any_two_axis_original_have_zero_cross_product
