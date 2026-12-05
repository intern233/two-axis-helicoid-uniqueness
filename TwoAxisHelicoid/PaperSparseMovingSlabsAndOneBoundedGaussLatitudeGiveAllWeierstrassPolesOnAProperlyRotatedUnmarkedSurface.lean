import TwoAxisHelicoid.PaperSparseMovingAffineSlabsAreEquivalentToAnActualDoublePoleHeightAxisOnAnUnmarkedFilledEnd
import TwoAxisHelicoid.PaperOneHighConnectedSectionAndOneBoundedPhysicalNormalLatitudeGiveAllActualEndWeierstrassPoles
import TwoAxisHelicoid.PaperOriginalHolomorphicEndChartsAndPhysicalHeightsTransportThroughEveryOrthogonalCoordinateChange
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology Matrix
open scoped Topology Matrix Manifold ContDiff RealInnerProductSpace

/-- The transported vertical coefficient is measured by the original actual
directional Hodge form in the pulled-back vertical direction. -/
theorem vertical_coefficient_of_the_rotated_inclusion_is_the_original_pulled_back_height
    {M : Set E3} (raw : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    (normal : IsGeometricUnitNormalField M N) {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    letI := S
    ∀ (E : PuncturedComplexEnd M), E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ∀ R:E3 ≃ₗᵢ[ℝ] E3,
    (fun z => immersionComplexCoefficient (fun w => WithLp.ofLp (R (E.coord.symm w:E3))) z 2)
    =ᶠ[𝓝[≠] (0:ℂ)] paperChartDirectionalHeight N E.coord (R.symm e3) := by
  let _ := S
  let _ := hS.1
  intro E he R
  let a := R.symm e3
  obtain ⟨target,_,_,_,P,measure⟩ := raw_annular_horizontal_chart_data raw normal hS E he
  let h := paperChartDirectionalHeight N E.coord a
  let H := fun z => (fun j => (a j:ℂ)) ⬝ᵥ (fun j => P j z)
  let Y := (fun q:M => WithLp.ofLp (q:E3)) ∘ E.coord.symm
  have data : ∀ᶠ z in 𝓝[≠] (0:ℂ), (H z).re=WithLp.ofLp a ⬝ᵥ Y z ∧ HasDerivAt H (h z) z := by
    filter_upwards [target,measure 0,measure 1,measure 2] with z hz h0 h1 h2
    constructor
    · simp only [H,vec3_dotProduct,add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,h0.1,h1.1,h2.1]
      rfl
    · have eq := paper_chart_directional_height_actual raw hS normal.continuous normal.unit E.coord he z hz a
      rw [show h z=paperChartDirectionalHeight N E.coord a z from rfl,eq,Fin.sum_univ_three]
      simpa only [H,vec3_dotProduct] using!
        (((h0.2.const_mul (a 0:ℂ)).add (h1.2.const_mul (a 1:ℂ))).add (h2.2.const_mul (a 2:ℂ)))
  have eq : (fun w => (R (E.coord.symm w:E3)) 2) =ᶠ[𝓝[≠] (0:ℂ)] (fun w=>0+(H w).re) := by
    filter_upwards [data] with w e
    rw [zero_add,e.1,←disk_cartesian_inner]
    change (R (E.coord.symm w:E3)) 2=inner ℝ (R.symm e3) (E.coord.symm w:E3)
    rw [←R.inner_map_map,R.apply_symm_apply,real_inner_comm,inner_e3]
  filter_upwards [punctured_germ_eventually_local eq,data] with z localEq dz
  change scalarComplexCoefficient (fun w=>(R (E.coord.symm w:E3)) 2) z=h z
  calc
    _ = scalarComplexCoefficient (fun w=>0+(H w).re) z := by unfold scalarComplexCoefficient;rw [localEq.fderiv_eq]
    _ = h z := scalarComplexCoefficient_of_real_part dz.2 0

/-- Arbitrarily sparse material circles in moving affine slabs select a proper
rotation of the original surface itself. For its transported conformal filling,
a curvature estimate on any one prescribed norm of the actual Gauss map
implies the full paper end-Weierstrass pole, residue and pitch assertion in
each compatible end chart of the rotated surface. -/
theorem sparse_original_affine_slabs_and_one_gauss_latitude_give_all_properly_rotated_end_weierstrass_poles
    {M : Set E3} (raw : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    (normal : IsGeometricUnitNormalField M N) {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    letI := S
    ∀ (E : PuncturedComplexEnd M), E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ∀ C>0, (∀ ε>0, ∃ r∈Ioo (0:ℝ) ε, ∃ a:E3, ‖a‖=1 ∧ ∃ c:ℝ, ∀ z:ℂ, ‖z‖=r →
      |inner ℝ a (E.coord.symm z:E3)-c|≤C/r) →
    ∃ R : E3 ≃ₗᵢ[ℝ] E3, paperRotationDeterminant R=1 ∧
      let P:=R '' M
      let Y:=fun z=>WithLp.ofLp (R (E.coord.symm z:E3))
      IsEmbeddedMinimalPuncturedTorus P ∧ ∃ (N':E3→E3) (T:ChartedSpace ℂ P),
      IsGeometricUnitNormalField P N' ∧ IsComplexStructureOf P N' T ∧
      letI:=T
      ∃ D:PuncturedComplexEnd P, D.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω P ∧
      (∀ z:ℂ,(D.coord.symm z:E3)=R (E.coord.symm z:E3)) ∧
      MeromorphicAt (fun z=>immersionComplexCoefficient Y z 2) 0 ∧
      meromorphicOrderAt (fun z=>immersionComplexCoefficient Y z 2) 0=((-2:ℤ):WithTop ℤ) ∧
      ∀ L:ℝ, (∃ B:ℝ, 0≤B ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ), Real.log ‖immersionGaussMap Y z‖=L →
        |chartGaussianCurvature Y z|≤B) →
      ∀ D':PuncturedComplexEnd P, D'.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω P → PaperEndWeierstrassPoles N' D' := by
  let _:=S
  let _:=hS.1
  intro E he C cp slabs
  obtain ⟨a,unit,ma,oa⟩ := (sparse_moving_affine_slabs_iff_a_true_physical_double_pole_axis raw normal hS E he).mp ⟨C,cp,slabs⟩
  obtain ⟨R,proper,align⟩ := paper_proper_rotation_with_prescribed_physical_height_axis a unit
  obtain ⟨rawP,N',T,normalP,hT,D,hd,physical⟩ :=
    any_orthogonal_change_of_spatial_coordinates_carries_the_given_induced_puncture_with_its_actual_parametrization raw normal hS R E he
  let _:=T
  let _:=hT.1
  let Y:=fun z=>WithLp.ofLp (R (E.coord.symm z:E3))
  let Z:=(fun q:R '' M=>WithLp.ofLp (q:E3)) ∘ D.coord.symm
  have YZ : Y=Z := funext fun z=>congrArg WithLp.ofLp (physical z).symm
  have eq := vertical_coefficient_of_the_rotated_inclusion_is_the_original_pulled_back_height raw normal hS E he R
  rw [align] at eq
  have mh : MeromorphicAt (fun z=>immersionComplexCoefficient Y z 2) 0 := ma.congr eq.symm
  have oh : meromorphicOrderAt (fun z=>immersionComplexCoefficient Y z 2) 0=((-2:ℤ):WithTop ℤ) := (meromorphicOrderAt_congr eq).trans oa
  refine ⟨R,proper,rawP,N',T,normalP,hT,D,hd,physical,mh,oh,?_⟩
  intro L curvature
  change ∃ B:ℝ, 0≤B ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ), Real.log ‖immersionGaussMap Y z‖=L → |chartGaussianCurvature Y z|≤B at curvature
  rw [YZ] at mh oh curvature
  obtain ⟨mg,og⟩:=bounded_gaussian_curvature_on_one_prescribed_actual_gauss_latitude_forces_the_logarithmic_double_pole rawP normalP hT D hd mh oh L curvature
  exact actual_double_poles_in_one_filled_chart_give_paper_end_weierstrass_poles_in_all_charts rawP normalP hT D hd mh oh mg og
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.vertical_coefficient_of_the_rotated_inclusion_is_the_original_pulled_back_height
#print axioms TwoAxisHelicoid.Paper.sparse_original_affine_slabs_and_one_gauss_latitude_give_all_properly_rotated_end_weierstrass_poles
