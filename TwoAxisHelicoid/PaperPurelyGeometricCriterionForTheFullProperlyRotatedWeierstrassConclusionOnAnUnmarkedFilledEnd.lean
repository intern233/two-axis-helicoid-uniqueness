import TwoAxisHelicoid.PaperAHeightDoublePoleAndOriginalCurvatureBoundAreExactlyTheFullWeierstrassEndPoles
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology Matrix
open scoped Topology Matrix Manifold ContDiff RealInnerProductSpace

/-- A condition entirely in the original, unrotated spatial immersion is
necessary and sufficient for full Weierstrass poles after a proper rotation:
bounded Gaussian curvature near the puncture, and freely moving affine slabs
of reciprocal width on arbitrarily sparse puncture circles. The same material
parametrization is transported pointwise to a genuine oriented chart on the
original rotated surface, and all its compatible end charts carry the poles. -/
theorem original_bounded_gaussian_curvature_and_sparse_affine_slabs_iff_all_properly_rotated_end_weierstrass_poles
    {M : Set E3} (raw : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    (normal : IsGeometricUnitNormalField M N) {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    letI := S
    ∀ (E : PuncturedComplexEnd M), E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    let X:=(fun q:M=>WithLp.ofLp (q:E3)) ∘ E.coord.symm
    ((∃ B:ℝ, 0≤B ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ), |chartGaussianCurvature X z|≤B) ∧
      (∃ C>0, ∀ ε>0, ∃ r∈Ioo (0:ℝ) ε, ∃ a:E3, ‖a‖=1 ∧ ∃ c:ℝ, ∀ z:ℂ, ‖z‖=r →
        |inner ℝ a (E.coord.symm z:E3)-c|≤C/r)) ↔
    ∃ R : E3 ≃ₗᵢ[ℝ] E3, paperRotationDeterminant R=1 ∧
      let P:=R '' M
      IsEmbeddedMinimalPuncturedTorus P ∧ ∃ (N':E3→E3) (T:ChartedSpace ℂ P),
      IsGeometricUnitNormalField P N' ∧ IsComplexStructureOf P N' T ∧
      letI:=T
      ∃ D:PuncturedComplexEnd P, D.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω P ∧
      (∀ z:ℂ,(D.coord.symm z:E3)=R (E.coord.symm z:E3)) ∧
      ∀ D':PuncturedComplexEnd P, D'.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω P → PaperEndWeierstrassPoles N' D' := by
  let _:=S
  let _:=hS.1
  intro E he X
  have invariant (R : E3 ≃ₗᵢ[ℝ] E3) (z:ℂ) : chartGaussianCurvature (fun w=>WithLp.ofLp (R (E.coord.symm w:E3))) z = chartGaussianCurvature X z := by
    change chartGaussianCurvature (fun w=>(paperRotationCoordinates R) (X w)) z=_
    simpa only [zero_add] using chartGaussianCurvature_orthogonal_affine (X:=X) (z:=z) (paperRotationCoordinates R) (paperRotationCoordinates_inner R) 0
  constructor
  · rintro ⟨⟨B,bp,bound⟩,C,cp,slabs⟩
    obtain ⟨R,proper,rawP,N',T,normalP,hT,D,hd,phys,_,_,criteria⟩ :=
      sparse_original_affine_slabs_and_one_gauss_latitude_give_all_properly_rotated_end_weierstrass_poles raw normal hS E he C cp slabs
    refine ⟨R,proper,rawP,N',T,normalP,hT,D,hd,phys,criteria 0 ⟨B,bp,?_⟩⟩
    filter_upwards [bound] with z hz
    exact fun _=>(invariant R z) ▸ hz
  rintro ⟨R,_,rawP,N',T,normalP,hT,D,hd,phys,allPoles⟩
  let _:=T
  let _:=hT.1
  let Y:=fun z=>WithLp.ofLp (R (E.coord.symm z:E3))
  let Z:=(fun q:R '' M=>WithLp.ofLp (q:E3)) ∘ D.coord.symm
  have YZ : Y=Z := funext fun z=>congrArg WithLp.ofLp (phys z).symm
  obtain ⟨mh,oh,_⟩:=allPoles D hd
  have target : D.coord.target∈𝓝[≠] (0:ℂ) := by
    rw [D.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ D.radius_pos)) self_mem_nhdsWithin
  have actual : paperChartHeight N' D.coord =ᶠ[𝓝[≠] (0:ℂ)] fun z=>immersionComplexCoefficient Z z 2 :=
    (show ∀ᶠ z in 𝓝[≠] (0:ℂ), z∈D.coord.target from target).mono fun z hz=>(paper_chart_coefficients_actual rawP hT normalP.continuous normalP.unit D.coord hd z hz).1.self_of_nhds
  have merZ := mh.congr actual
  have ordZ := (meromorphicOrderAt_congr actual).symm.trans oh
  obtain ⟨B,bp,bound⟩:=(a_height_double_pole_makes_a_uniform_original_curvature_bound_equivalent_to_all_end_weierstrass_poles rawP normalP hT D hd merZ ordZ).mpr allPoles
  have merY : MeromorphicAt (fun z=>immersionComplexCoefficient Y z 2) 0 := YZ ▸ merZ
  have ordY : meromorphicOrderAt (fun z=>immersionComplexCoefficient Y z 2) 0=((-2:ℤ):WithTop ℤ) := YZ ▸ ordZ
  have unit : ‖R.symm e3‖=1 := by
    rw [R.symm.norm_map]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [e3,norm_coord_sq]
    norm_num
  have align := vertical_coefficient_of_the_rotated_inclusion_is_the_original_pulled_back_height raw normal hS E he R
  refine ⟨⟨B,bp,?_⟩,(sparse_moving_affine_slabs_iff_a_true_physical_double_pole_axis raw normal hS E he).mpr
    ⟨R.symm e3,unit,merY.congr align,(meromorphicOrderAt_congr align).symm.trans ordY⟩⟩
  filter_upwards [bound] with z hz
  change |chartGaussianCurvature Z z|≤B at hz
  rw [←YZ] at hz
  exact (invariant R z) ▸ hz
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_bounded_gaussian_curvature_and_sparse_affine_slabs_iff_all_properly_rotated_end_weierstrass_poles
