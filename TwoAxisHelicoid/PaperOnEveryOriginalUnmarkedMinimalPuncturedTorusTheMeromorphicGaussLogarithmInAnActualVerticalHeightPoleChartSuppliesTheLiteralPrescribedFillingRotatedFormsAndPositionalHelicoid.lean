import TwoAxisHelicoid.PaperConstruction29ForEveryUnmarkedOriginalSurfaceHasThePrescribedGenusOneFillingAndAProperRotationWhoseActualHeightHasADoublePoleInEveryOrientedEndChart
import TwoAxisHelicoid.PaperCofinalUncountableConnectedPhysicalSectionsAndBoundedCurvatureOnOneActualNormalLatitudeGiveEveryLiteralConclusionOfConstruction29OnAnUnmarkedOriginalSurface
import TwoAxisHelicoid.PaperRawQualitativeLogOrder

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Topology Metric
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- The analytic input asks only for meromorphicity in an actual physical
height chart. The meromorphic orders, a nonzero real pitch and the exact
holomorphic remainder are consequences in the original prescribed filling. -/
theorem the_actual_local_meromorphic_gauss_differential_implication_yields_construction_2_9_parts_2_3_4_on_every_unmarked_surface_in_its_prescribed_complex_structure
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (merGauss:∀{P:Set E3},IsEmbeddedMinimalPuncturedTorus P →
      ∀{ν:E3→E3},IsGeometricUnitNormalField P ν → ∀{T:ChartedSpace ℂ P},IsComplexStructureOf P ν T →
      letI:=T
      ∀D:PuncturedComplexEnd P,D.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω P →
        let Z:=(fun q:P=>WithLp.ofLp (q:E3)) ∘ D.coord.symm
        MeromorphicAt (fun z=>immersionComplexCoefficient Z z 2) 0 →
          MeromorphicAt (immersionGaussLogDerivative Z) 0):
    PrescribedGenusOneFillingWithRotatedPaperForms s M N S ∧
      ∃H:Set E3,IsHelicoid H ∧ DistTendsToZero M H:=by
  let _:=S
  let _:=hS.1
  have raw:IsEmbeddedMinimalPuncturedTorus M:=⟨s,hs⟩
  obtain ⟨E,J,he,infty,fill⟩:=paper_construction_2_9_part_2 s hs normal hS
  obtain ⟨R,det,height⟩:=paper_construction_2_9_part_3_height_double_pole s hs normal hS
  obtain ⟨hm,ho⟩:=height E he
  obtain ⟨rawP,np,T,hT,D,hd,phys⟩:=a_proper_rotation_transports_the_prescribed_normal_and_original_filled_chart_exactly raw normal hS R det E he
  let _:=T
  let _:=hT.1
  let ν:=fun y:E3=>R (N (R.symm y))
  let Z:=(fun q:R '' M=>WithLp.ofLp (q:E3)) ∘ D.coord.symm
  let V:=fun z=>WithLp.ofLp (R (E.coord.symm z:E3))
  have zv:Z=V:=funext fun z=>congrArg WithLp.ofLp (phys z)
  have target:∀ᶠ z in 𝓝[≠](0:ℂ), z∈E.coord.target:=by
    rw [E.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  have dst:∀ᶠ z in 𝓝[≠](0:ℂ), z∈D.coord.target:=by
    rw [D.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ D.radius_pos)) self_mem_nhdsWithin
  have pair:=target.mono fun z hz=>a_proper_rotation_identifies_the_literal_pulled_back_chart_forms_with_both_measured_coefficients raw normal hS R det E.coord he z hz
  have hZ:rotatedMaterialHeightCoefficient N R E.coord =ᶠ[𝓝[≠](0:ℂ)] fun z=>immersionComplexCoefficient Z z 2:=by
    rw [zv]
    exact pair.mono fun _ e=>e.1
  have wZ:paperChartRotatedOmega N R E.coord =ᶠ[𝓝[≠](0:ℂ)] immersionGaussLogDerivative Z:=by
    rw [zv]
    exact pair.mono fun _ e=>e.2
  have hmZ:=hm.congr hZ
  have hoZ:meromorphicOrderAt (fun z=>immersionComplexCoefficient Z z 2) 0=((-2:ℤ):WithTop ℤ):=(meromorphicOrderAt_congr hZ).symm.trans ho
  have wm:=merGauss rawP np hT D hd hmZ
  have wo:=raw_meromorphic_gauss_differential_order_of_height_double_pole rawP np hT D hd hmZ hoZ wm
  obtain ⟨_,_,_,_,_,_,β,bn,Q,_⟩:=actual_double_poles_in_one_filled_chart_give_paper_end_weierstrass_poles_in_all_charts rawP np hT D hd hmZ hoZ wm wo D hd
  have ph:paperChartHeight ν D.coord =ᶠ[𝓝[≠](0:ℂ)] fun z=>immersionComplexCoefficient Z z 2:=
    dst.mono fun z hz=>(paper_chart_coefficients_actual rawP hT np.continuous np.unit D.coord hd z hz).1.self_of_nhds
  have pw:paperChartOmega ν D.coord =ᶠ[𝓝[≠](0:ℂ)] immersionGaussLogDerivative Z:=
    dst.mono fun z hz=>(paper_chart_coefficients_actual rawP hT np.continuous np.unit D.coord hd z hz).2.2
  have literal:PrescribedGenusOneFillingWithRotatedPaperForms s M N S:=by
    refine ⟨E,J,R,β,he,infty,fill,det,bn,hm,ho,wm.congr wZ.symm,(meromorphicOrderAt_congr wZ).trans wo,?_⟩
    obtain ⟨A,ah,eq⟩:=Q
    refine ⟨A,ah,?_⟩
    filter_upwards [eq,hZ.trans ph.symm,wZ.trans pw.symm] with z same hh ww
    rwa [ww,hh]
  exact ⟨literal,(on_each_original_surface_positional_helicoid_existence_iff_the_prescribed_genus_one_filling_and_rotated_paper_forms s hs normal hS).mpr literal⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_local_meromorphic_gauss_differential_implication_yields_construction_2_9_parts_2_3_4_on_every_unmarked_surface_in_its_prescribed_complex_structure
