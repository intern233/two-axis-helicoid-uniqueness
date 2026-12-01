import TwoAxisHelicoid.GivenMarkedEndOrders
import TwoAxisHelicoid.PaperGivenRhombicCoordinates
import TwoAxisHelicoid.PaperInducedConformalEnd
import TwoAxisHelicoid.GeometricExteriorAnyEndPoles

/-! Actual height and Gauss-log orders in every permitted marking,
derived from the standard-position surface rather than supplied as data. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology Manifold ContDiff
set_option maxHeartbeats 2000000

theorem paper_given_rhombic_orders {M : Set E3} {p : ℝ}
    (standard : InStandardPosition M p) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (normal : ContinuousOn N M) (unit : ∀ x∈M,‖N x‖=1) :
    letI:=S
    ∀ (E : PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    letI:=compactifiedEndAtlas E
    ∀ {L : PeriodPair} (J : OnePoint M ≃ₜ PeriodTorus L),J OnePoint.infty=0 →
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J → ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J.symm →
    MeromorphicAt (fun z=>immersionComplexCoefficient (paperMarkedCover J) z 2) 0 ∧
    meromorphicOrderAt (fun z=>immersionComplexCoefficient (paperMarkedCover J) z 2) 0=-2 ∧
    MeromorphicAt (immersionGaussLogDerivative (paperMarkedCover J)) 0 ∧
    meromorphicOrderAt (immersionGaussLogDerivative (paperMarkedCover J)) 0=-2 := by
  let _:=S
  let _:=hS.1
  intro E hol
  let _:=compactifiedEndAtlas E
  intro L J zero hj hi
  obtain ⟨E₀,_,_,D,_⟩ := paper_standard_induced_conformal_end standard hS normal unit
  let X : M → Fin 3 → ℝ:=fun x=>WithLp.ofLp (x:E3)
  have cx : Continuous X:=(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3=>ℝ)).continuous.comp continuous_subtype_val
  have charts : ∀ d∈atlas ℂ M,HarmonicImmersionChart X d := by
    intro d hd w hw
    obtain ⟨reg,harm⟩ := paper_induced_atlas_harmonic standard.1.1 hS normal unit d hd
    exact ⟨fun j=>(harm w hw).1.comp_CLM (ContinuousLinearMap.proj j),(harm w hw).2,(reg w hw).2⟩
  obtain ⟨hm,ho,_,gm,go,_⟩ := D.poles_in_any_end cx charts E₀.connected_tails E hol
  let A : GeometricDoublePoleEnd X:=⟨E,hol,hm,ho,gm,go⟩
  exact A.given_marked_orders charts J zero hj hi

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_given_rhombic_orders
