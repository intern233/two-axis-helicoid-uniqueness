import TwoAxisHelicoid.PaperLocallyRealAnalyticHeightsOnACompactMaterialArcHaveFiniteZerosOrVanishIdentically
import TwoAxisHelicoid.PaperEveryTrueHeightIsRealAnalyticInTransversePhysicalProjectionCoordinates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace Complex
open scoped Topology RealInnerProductSpace unitInterval ContDiff
/-- Zeros of a true compact projected semicircle are finite unless its
entire actual material lift has zero height. No hypothesis on the
compact arc's zeros, or on an extension of the material parametrization,
is needed. -/
theorem the_height_on_a_true_transverse_compact_semicircle_has_finitely_many_zeros_or_vanishes_identically
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {m:E3}(P:E3→L[ℝ]ℂ)(iso:∀v,‖fixedNormalProjection m v‖=‖P v‖)
    (h:E3→L[ℝ]ℝ)(B:ℝ)(γ:C(unitInterval,s.carrier)):
    let X:=coordinateToEuclidean ∘ s.position
    (∀t:unitInterval,P (X (γ t))=(B:ℂ)*Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I) ∧ inner ℝ m (N (X (γ t)))≠0) →
    {t:unitInterval|h (X (γ t))=0}.Finite ∨ ∀t:unitInterval,h (X (γ t))=0:=by
  intro X data
  let H:=h ∘ X ∘ γ
  have hc:Continuous H:=h.continuous.comp (coordinateToEuclidean.continuous.comp (s.closedEmbedding.continuous.comp γ.continuous))
  apply locally_real_analytic_heights_on_a_compact_material_arc_have_finite_zeros_or_vanish_identically H hc
  let α:=fun t:ℝ=>(B:ℂ)*Complex.exp (((Real.pi*t:ℝ):ℂ)*Complex.I)
  have an(t:ℝ):AnalyticAt ℝ α t:=by
    apply ContDiffAt.analyticAt
    dsimp only [α]
    change ContDiffAt ℝ ω (fun q:ℝ=>(B:ℂ)*Complex.exp (Complex.ofRealCLM (Real.pi*q)*Complex.I)) t
    fun_prop
  intro t
  obtain ⟨f,af,near⟩:=each_linear_physical_height_has_a_real_analytic_germ_in_transverse_projection_coordinates s normal P iso h (γ t) (data t).2
  have center:P (X (γ t))=α t:=(data t).1
  refine ⟨f ∘ α,(center ▸ af).comp (an t),?_⟩
  filter_upwards [γ.continuous.continuousAt near] with u hu
  exact hu.trans (congrArg f (data u).1)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_height_on_a_true_transverse_compact_semicircle_has_finitely_many_zeros_or_vanishes_identically
