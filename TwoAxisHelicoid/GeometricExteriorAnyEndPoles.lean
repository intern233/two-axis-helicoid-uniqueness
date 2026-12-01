import TwoAxisHelicoid.HolomorphicEndCoordinateGerm
import TwoAxisHelicoid.GeometricExteriorPoleExpansions
import TwoAxisHelicoid.ActualEndCoefficientPullback
import TwoAxisHelicoid.PoleHolomorphicDifference

/-! The actual two measured one-forms, in EVERY given holomorphic end
coordinate: both double poles have zero residue and their proportional
polar part has one unique nonzero real coefficient. -/
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology Manifold ContDiff
set_option maxHeartbeats 1800000

theorem GeometricExteriorCoordinate.poles_in_any_end {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    {X : M → Fin 3 → ℝ} (D : GeometricExteriorCoordinate X) (cx : Continuous X)
    (charts : ∀ e∈atlas ℂ M,HarmonicImmersionChart X e) (tails : HasConnectedCompactTails M)
    (E : PuncturedComplexEnd M) (hol : E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M) :
    let Y:=X ∘ E.coord.symm
    let h:=fun z=>immersionComplexCoefficient Y z 2
    let w:=immersionGaussLogDerivative Y
    MeromorphicAt h 0 ∧ meromorphicOrderAt h 0=(-2:ℤ) ∧ HasPunctureResidue h 0 ∧
    MeromorphicAt w 0 ∧ meromorphicOrderAt w 0=(-2:ℤ) ∧ HasPunctureResidue w 0 ∧
    (∃ Q : ℂ → ℂ,AnalyticAt ℂ Q 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),w z-I*(D.pitch:ℂ)*h z=Q z) ∧
    ∀ a : ℝ,(∃ Q : ℂ → ℂ,AnalyticAt ℂ Q 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),w z-I*(a:ℂ)*h z=Q z) ↔ a=D.pitch := by
  intro Y h w
  obtain ⟨P,_,_,polar⟩ := D.exact_pole_expansions cx charts tails
  let Z:=X ∘ P.endChart.coord.symm
  have target : P.endChart.coord.target∈𝓝[≠] (0:ℂ) := by
    rw [P.endChart.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ P.endChart.radius_pos)) self_mem_nhdsWithin
  have non : ∀ᶠ z in 𝓝[≠] (0:ℂ),immersionComplexCoefficient Z z 2≠0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero P.height).mp (by rw [P.heightOrder];norm_num)
  have regular : ∀ᶠ z in 𝓝[≠] (0:ℂ),DifferentiableAt ℝ Z z ∧ DifferentiableAt ℂ (immersionGaussMap Z) z := by
    filter_upwards [target,non] with z hz hn
    obtain ⟨harm,conform,_⟩ := harmonic_immersion_chart_maximal charts P.holomorphic z hz
    exact ⟨(analyticAt_pi_iff.mpr fun j=>_root_.HarmonicAt.analyticAt (harm j)).differentiableAt,
      (immersionGaussMap_differentiableAt_of_coefficients (fun j=>scalarComplexCoefficient_analyticAt (harm j))
        (immersionComplexCoefficient_null conform) hn).1⟩
  obtain ⟨u,au,uz,un,germ⟩ := holomorphic_end_coordinate_germ E P.endChart hol P.holomorphic
  have same : Y =ᶠ[𝓝[≠] (0:ℂ)] Z ∘ u := germ.mono fun z hz=>congrArg X hz.2.symm
  have pull:=actual_end_coefficient_pullback au uz un same regular
  have oldH : ∀ᶠ z in 𝓝[≠] (0:ℂ),immersionComplexCoefficient Z z 2=(-1:ℂ)/z^2+(0:ℂ) := by
    simpa only [add_zero] using polar.mono (fun _ hz=>hz.1)
  have oldW : ∀ᶠ z in 𝓝[≠] (0:ℂ),immersionGaussLogDerivative Z z=(-I*(D.pitch:ℂ))/z^2+deriv D.correction z := by
    filter_upwards [polar] with z hz
    rw [hz.1] at hz
    linear_combination hz.2
  obtain ⟨rh,arh,eh⟩ := residue_free_double_pole_change_coordinate au uz un analyticAt_const oldH
    (pull.mono fun z hz=>hz.1 2)
  obtain ⟨rw,arw,ew⟩ := residue_free_double_pole_change_coordinate au uz un D.analytic.deriv oldW
    (pull.mono fun z hz=>hz.2)
  have orders:=actual_end_double_poles_change_coordinate au un same (uz.symm ▸ regular)
    (uz.symm ▸ P.height) (uz.symm ▸ P.gauss)
  have ho : meromorphicOrderAt h 0=(-2:ℤ) := orders.2.1.trans (by simpa [uz,Z] using P.heightOrder)
  have wo : meromorphicOrderAt w 0=(-2:ℤ) := orders.2.2.2.trans (by simpa [uz,Z] using P.gaussOrder)
  let Q : ℂ → ℂ:=fun z=>rw z-I*(D.pitch:ℂ)*rh z
  have aq : AnalyticAt ℂ Q 0 := arw.sub (analyticAt_const.mul arh)
  have eq : ∀ᶠ z in 𝓝[≠] (0:ℂ),w z-I*(D.pitch:ℂ)*h z=Q z := by
    filter_upwards [eh,ew] with z hz he
    change h z=_ at hz
    change w z=_ at he
    rw [hz,he]
    dsimp only [Q]
    ring
  refine ⟨orders.1,ho,hasPunctureResidue_zero_of_double_pole_expansion arh eh,
    orders.2.2.1,wo,hasPunctureResidue_zero_of_double_pole_expansion arw ew,⟨Q,aq,eq⟩,?_⟩
  intro a
  constructor
  · rintro ⟨R,ar,er⟩
    exact double_pole_holomorphic_difference_unique ho ar aq er eq
  · rintro rfl
    exact ⟨Q,aq,eq⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.GeometricExteriorCoordinate.poles_in_any_end
