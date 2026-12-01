import TwoAxisHelicoid.PaperEndWeierstrassPoles
import TwoAxisHelicoid.PaperProperRotation
import TwoAxisHelicoid.MeromorphicHeightDirection

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Matrix Metric
open scoped Topology Manifold ContDiff RealInnerProductSpace
set_option maxHeartbeats 1800000

/-- The height-plus-Hodge form in an arbitrary real spatial direction. -/
def paperDirectionalHodgeForm (e n v:E3) : ℂ :=
  (⟪v,e⟫:ℂ)-I*(⟪cross3 n v,e⟫:ℂ)

def paperChartDirectionalHeight {M:Set E3} (N:E3 → E3)
    (c:OpenPartialHomeomorph M ℂ) (e:E3) (z:ℂ) : ℂ :=
  paperDirectionalHodgeForm e (N (c.symm z)) (fderiv ℝ (fun w=>(c.symm w:E3)) z 1)

theorem paperDirectionalHodgeForm_coordinates (e n v:E3) :
    paperDirectionalHodgeForm e n v=∑ j,(e j:ℂ)*paperCoordinateHodgeForm n v j := by
  apply Complex.ext <;>
    simp [paperDirectionalHodgeForm,paperCoordinateHodgeForm,
      EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three]
  ring

/-- A proper rotation pulls back its height form to the original
height form in direction R⁻¹e₃, with the genuine Hodge operation. -/
theorem paperDirectionalHodgeForm_rotation (R:E3 ≃ₗᵢ[ℝ] E3)
    (hR:paperRotationDeterminant R=1) (n v:E3) :
    paperHeightDifferentialAmbient (R n) (R v)=paperDirectionalHodgeForm (R.symm e3) n v := by
  have coord (a:E3):(R a) 2=⟪a,R.symm e3⟫ := by
    rw [← R.inner_map_map, R.apply_symm_apply,inner_e3]
  rw [paperHeightDifferentialAmbient_apply,paperProperRotation_cross R hR,coord,coord]
  rfl

theorem paper_chart_directional_height_actual {M:Set E3}
    (hM:IsEmbeddedMinimalPuncturedTorus M) {N:E3 → E3}
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (normal:ContinuousOn N M) (unit:∀ x∈M,‖N x‖=1) :
    letI:=S
    ∀ c∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M,∀ z∈c.target,∀ e:E3,
      paperChartDirectionalHeight N c e z=
        ∑ j,(e j:ℂ)*immersionComplexCoefficient ((fun x:M=>WithLp.ofLp (x:E3))∘c.symm) z j := by
  let _:=S
  let _:=hS.1
  intro c hc z hz e
  let X:ℂ → Fin 3 → ℝ:=(fun x:M=>WithLp.ofLp (x:E3))∘c.symm
  have charts:∀ d∈atlas ℂ M,HarmonicImmersionChart (fun x:M=>WithLp.ofLp (x:E3)) d := by
    intro d hd w hw
    obtain ⟨reg,harm⟩:=paper_induced_atlas_harmonic hM hS normal unit d hd
    exact ⟨fun j=>(harm w hw).1.comp_CLM (ContinuousLinearMap.proj j),(harm w hw).2,(reg w hw).2⟩
  have harm:=(harmonic_immersion_chart_maximal charts hc z hz).1
  have diff:DifferentiableAt ℝ X z:=
    (analyticAt_pi_iff.mpr fun j=>_root_.HarmonicAt.analyticAt (harm j)).differentiableAt
  rw [paperChartDirectionalHeight,paperDirectionalHodgeForm_coordinates]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  simpa only [mul_one] using! actual_coordinate_hodge_coefficient diff (N (c.symm z))
    (paper_maximal_chart_tangent hS unit c hc z hz) 1 j

/-- The meromorphic-direction claim for the actual original standard
surface, the specified normal, and EVERY genuine holomorphic end chart.
The ordinary height and Gauss poles are deduced from the surface; the
only direction premise is the meromorphy under investigation. -/
theorem paper_meromorphic_height_direction_vertical {M:Set E3} {p:ℝ}
    (standard:InStandardPosition M p) {N:E3 → E3}
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (normal:ContinuousOn N M) (unit:∀ x∈M,‖N x‖=1) :
    letI:=S
    ∀ E:PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ∀ e:E3,MeromorphicAt (paperChartDirectionalHeight N E.coord e) 0 → e 0=0 ∧ e 1=0 := by
  let _:=S
  let _:=hS.1
  intro E hE e he
  let X:ℂ → Fin 3 → ℝ:=(fun x:M=>WithLp.ofLp (x:E3))∘E.coord.symm
  let P:=immersionComplexCoefficient X
  have target:E.coord.target∈𝓝[≠] (0:ℂ) := by
    rw [E.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  have charts:∀ d∈atlas ℂ M,HarmonicImmersionChart (fun x:M=>WithLp.ofLp (x:E3)) d := by
    intro d hd w hw
    obtain ⟨reg,harm⟩:=paper_induced_atlas_harmonic standard.1.1 hS normal unit d hd
    exact ⟨fun j=>(harm w hw).1.comp_CLM (ContinuousLinearMap.proj j),(harm w hw).2,(reg w hw).2⟩
  have regular:∀ᶠ z in 𝓝[≠] (0:ℂ),
      (∀ j,AnalyticAt ℂ (fun w=>P w j) z) ∧ ComplexNull (P z) := by
    filter_upwards [target] with z hz
    obtain ⟨harm,conform,_⟩:=harmonic_immersion_chart_maximal charts hE z hz
    exact ⟨fun j=>scalarComplexCoefficient_analyticAt (harm j),immersionComplexCoefficient_null conform⟩
  have heq:paperChartHeight N E.coord =ᶠ[𝓝[≠] (0:ℂ)] fun z=>P z 2 := by
    filter_upwards [target] with z hz
    exact (paper_chart_coefficients_actual standard.1.1 hS normal unit E.coord hE z hz).1.self_of_nhds
  have weq:paperChartOmega N E.coord =ᶠ[𝓝[≠] (0:ℂ)] logDeriv (fun z=>nullGauss (P z)) := by
    filter_upwards [target] with z hz
    exact (paper_chart_coefficients_actual standard.1.1 hS normal unit E.coord hE z hz).2.2
  obtain ⟨hm,ho,_,_,wo,_⟩:=
    (paper_definition_proposition_5_5 standard hS normal unit).2.2 E hE
  apply meromorphic_null_height_direction_vertical (regular.mono fun _ h=>h.1)
    (regular.mono fun _ h=>h.2) (hm.congr heq) ((meromorphicOrderAt_congr heq).symm.trans ho)
    ((meromorphicOrderAt_congr weq).symm.trans wo) (WithLp.ofLp e)
  apply he.congr
  filter_upwards [target] with z hz
  exact paper_chart_directional_height_actual standard.1.1 hS normal unit E.coord hE z hz e

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paperDirectionalHodgeForm_rotation
#print axioms TwoAxisHelicoid.Paper.paper_meromorphic_height_direction_vertical
