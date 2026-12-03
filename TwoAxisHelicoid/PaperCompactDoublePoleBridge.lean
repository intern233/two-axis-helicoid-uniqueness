import TwoAxisHelicoid.GeometricDoublePolesWithoutGaussCount
import TwoAxisHelicoid.IdentifiedConformalPoleFilling
import TwoAxisHelicoid.PoleRatioRegularRemainder
import TwoAxisHelicoid.PaperConstruction29Part4Bridge

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Topology
open scoped Topology Manifold ContDiff

def modelHasRegularDifference {M : Type*} [TopologicalSpace M] {X : M → Fin 3 → ℝ}
    (A : CompactDoublePoleModel X) (β : ℝ) : Prop :=
  let Z := A.frame.homeo ∘ A.spatial ∘ A.chart.symm
  ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
    immersionGaussLogDerivative Z z - I * (β : ℂ) * immersionComplexCoefficient Z z 2 = Q z

/-- For any surface satisfying the unaugmented standing hypotheses, a compact
isothermal double-pole model already supplies the regular difference of 2.9(3)
in its original marked coordinate and spatial frame. -/
theorem PaperSurface.compactDoublePoles_parts23 (s : PaperSurface)
    (A : CompactDoublePoleModel s.position) :
    ∃ B : Construction29Parts23Model s.position, B.toCompactDoublePoleModel = A ∧
      B.pitch ≠ 0 ∧ ∀ β : ℝ, modelHasRegularDifference A β → β = B.pitch := by
  let _ := punctured_torus_is_path_connected s.modelTorus
  let _ : ConnectedSpace s.carrier :=
    s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  let X := s.position
  let Z := A.frame.homeo ∘ A.spatial ∘ A.chart.symm
  have transfer {e : OpenPartialHomeomorph s.carrier ℂ} (h : InducedIsothermalChart X e) :
      HarmonicImmersionChart X e := real_minimal_isothermal_chart_harmonic s.smooth s.immersion s.minimal h
  obtain ⟨S,man,iso,mark⟩ :=
    puncture_pullback_isothermal_atlas A.point A.marking X A.spatial A.agrees A.isothermal
  let _ := S
  let _ := man
  let _ := punctured_complex_curve_noncompact A.point
  let _ : NoncompactSpace s.carrier := ⟨fun h => noncompact_univ {q : A.model // q≠A.point} (by
    simpa only [image_univ,A.marking.surjective.range_eq] using h.image A.marking.continuous)⟩
  obtain ⟨p⟩ : Nonempty s.carrier := inferInstance
  let Y := A.frame.homeo ∘ X
  have embedded : IsClosedEmbedding Y := A.frame.homeo.isClosedEmbedding.comp s.closedEmbedding
  have harm := fun e he => transfer (iso e he)
  have yc := orthogonal_affine_harmonic_charts X harm A.frame.linear.toLinearEquiv A.frame.orthogonal A.frame.offset
  obtain ⟨P,_,same⟩ := identified_conformal_pole_filling p A.point A.marking mark A.chart
    A.holomorphic A.end_mem A.centered Y (A.frame.homeo ∘ A.spatial)
    (fun x => congrArg A.frame.homeo (A.agrees x)) A.height A.heightOrder A.gauss A.gaussOrder
  obtain ⟨_,D,_,Q,qa,regular⟩ := geometric_double_poles_give_height_end Y embedded yc P
  obtain ⟨height,gauss⟩ := spatial_equal_germ_end_coefficients same
  have measured : ∀ᶠ z in 𝓝[≠] (0:ℂ), immersionGaussLogDerivative Z z -
      I*(D.pitch:ℂ)*immersionComplexCoefficient Z z 2=Q z := by
    filter_upwards [height,gauss,regular] with z hz gz eq
    change immersionGaussLogDerivative (Y ∘ P.endChart.coord.symm) z = immersionGaussLogDerivative Z z at gz
    change immersionComplexCoefficient (Y ∘ P.endChart.coord.symm) z = immersionComplexCoefficient Z z at hz
    simpa only [gz,hz] using eq
  have negative : meromorphicOrderAt (fun z => immersionComplexCoefficient Z z 2) 0<0 := by
    rw [A.heightOrder]
    decide
  have ratio := regular_pole_coefficient_eq_laurent_ratio A.gauss A.height
    (A.gaussOrder.trans A.heightOrder.symm) negative qa.continuousAt measured
  refine ⟨{ toCompactDoublePoleModel := A, pitch := D.pitch, remainder := ⟨Q,qa,measured⟩ },
    rfl,D.pitch_ne,?_⟩
  rintro β ⟨U,hU,hβ⟩
  exact ofReal_inj.mp (mul_left_cancel₀ I_ne_zero (ratio.2.2 (I*(β:ℂ)) U hU.continuousAt hβ))

/-- Construction 2.9(4) for an actual PaperSurface follows from just the given
compact double-pole model. No asymptote, matching pitch, or regular remainder is assumed. -/
theorem PaperSurface.asymptotic_helicoid_of_compactDoublePoles (s : PaperSurface)
    (A : CompactDoublePoleModel s.position) :
    ∃ H : Set E3, IsHelicoid H ∧ DistTendsToZero s.image H := by
  obtain ⟨B,_⟩ := s.compactDoublePoles_parts23 A
  exact paper_construction_2_9_part_4_of_parts_2_3 s B

end TwoAxisHelicoid.Paper
