import TwoAxisHelicoid.PaperAClosestHorizontalLevelPointAlignsTheTrueTangentNormalWithItsRadialPlane
import TwoAxisHelicoid.PaperAllButFinitelyManyWholePhysicalSectionComponentsAvoidEachPrescribedCompactCore
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- At a point realizing the least physical radius of its horizontal
section component, the actual prescribed unit normal is in the meridian
plane spanned by the radial direction and the true vertical axis.
No regular-value assumption is necessary. -/
theorem the_true_surface_normal_at_a_closest_point_of_any_horizontal_component_lies_in_the_radial_vertical_plane
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(c:ℝ):
    let L:={x:M|(x:E3) 2=c}
    ∀p:L,(∀q∈connectedComponent p,‖(p.val:E3)‖≤‖(q.val:E3)‖)→
    (p.val:E3) 0*(N p.val) 1=(p.val:E3) 1*(N p.val) 0:=by
  let _:=S
  let _:=hS.1
  intro L p minimal
  let e:=chartAt ℂ p.val
  let z:=e p.val
  let X:=fun w:ℂ=>(e.symm w:E3)
  have atlas:e∈atlas ℂ M:=chart_mem_atlas ℂ p.val
  have sp:p.val∈e.source:=mem_chart_source ℂ p.val
  have zt:z∈e.target:=e.map_source sp
  have back:e.symm z=p.val:=e.left_inv sp
  obtain ⟨D,der,_,_,_,k,kp,orient⟩:=hS.2 e atlas z zt
  obtain ⟨reg,_⟩:=paper_induced_atlas_harmonic raw hS normal.continuous normal.unit e atlas
  have cd:ContDiffAt ℝ 1 X z:=coordinateToEuclidean.contDiff.contDiffAt.comp z ((reg z zt).1.of_le (by decide))
  have strict:HasStrictFDerivAt X D z:=cd.hasStrictFDerivAt' der (by norm_num)
  obtain ⟨V,vo,eq⟩:=isOpen_induced_iff.mp (each_actual_horizontal_plane_of_the_original_surface_has_open_connected_components raw c p)
  have vp:p.val∈V:=by change p∈Subtype.val ⁻¹' V;rw [eq];exact mem_connectedComponent
  have near:∀ᶠ w in 𝓝 z,e.symm w∈V:=(e.symm.continuousAt zt).eventually (back ▸ vo.mem_nhds vp)
  have extrem:IsLocalMinOn (fun w=>‖X w‖^2) {w|(X w) 2=(X z) 2} z:=by
    change ∀ᶠ w in 𝓝[{w:ℂ|(X w) 2=(X z) 2}] z,‖X z‖^2≤‖X w‖^2
    filter_upwards [mem_nhdsWithin_of_mem_nhds near,self_mem_nhdsWithin] with w vw same
    have atLvl:(X w) 2=c:=(show (X w) 2=(X z) 2 from same).trans ((congrArg (fun q:M=>(q:E3) 2) back).trans p.property)
    let q:L:=⟨e.symm w,atLvl⟩
    have comp:q∈connectedComponent p:=by rw [←eq];exact vw
    have closest:=minimal q comp
    change ‖(e.symm z:E3)‖^2≤‖(e.symm w:E3)‖^2
    rw [back]
    exact pow_le_pow_left₀ (norm_nonneg _) closest 2
  have result:=a_horizontal_slice_radial_minimum_aligns_the_horizontal_tangent_normal X z D strict extrem
  rw [orient] at result
  change (e.symm z:E3) 0*(k*(N (e.symm z)) 1)=(e.symm z:E3) 1*(k*(N (e.symm z)) 0) at result
  rw [back] at result
  apply mul_left_cancel₀ kp.ne'
  linear_combination result
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_surface_normal_at_a_closest_point_of_any_horizontal_component_lies_in_the_radial_vertical_plane
