import TwoAxisHelicoid.ExteriorOnePointPoleModel
import TwoAxisHelicoid.CompactDoublePoleModel
import TwoAxisHelicoid.GeometricEndFromCapDifferentials

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Bornology Topology
open scoped Topology ContDiff Manifold

private theorem puncture_finite_isothermal {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ,ℂ) ω M] {X : M → Fin 3 → ℝ}
    (charts : ∀ d∈atlas ℂ M, HarmonicImmersionChart X d) (E : PuncturedComplexEnd M)
    (hol : E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M) :
    let _ := compactifiedEndAtlas E
    IsothermalAwayFromPoint (fun q : OnePoint M => q.elim 0 X) OnePoint.infty := by
  let _ := compactifiedEndAtlas E
  change IsothermalAwayFromPoint (fun q : OnePoint M => q.elim 0 X) OnePoint.infty
  intro c hc w hw finite
  change (∃ e∈atlas ℂ M, c=finiteOnePointChart e) ∨ c=E.filledChart at hc
  rcases hc with ⟨e,member,rfl⟩|rfl
  · obtain ⟨harm,conf,imm⟩ := charts e member w hw
    exact ⟨(analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (harm j)).contDiffAt,imm,conf⟩
  · have nz : w≠0 := fun zero => finite (by change E.filledInverse w=OnePoint.infty; simp [zero,PuncturedComplexEnd.filledInverse])
    obtain ⟨harm,conf,imm⟩ := harmonic_immersion_chart_maximal charts hol w (E.mem_target_of_ball_ne hw nz)
    let Z := (fun q : OnePoint M => q.elim 0 X) ∘ E.filledChart.symm
    have eq : Z=ᶠ[𝓝 w] X ∘ E.coord.symm := by
      filter_upwards [eventually_ne_nhds nz] with v hv
      change (E.filledInverse v).elim 0 X=X (E.coord.symm v)
      simp [PuncturedComplexEnd.filledInverse,hv]
    have sm : ContDiffAt ℝ ∞ (X ∘ E.coord.symm) w := (analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (harm j)).contDiffAt
    have sZ := sm.congr_of_eventuallyEq eq
    refine ⟨sZ,?_,?_⟩
    · rw [show fderiv ℝ Z w=fderiv ℝ (X ∘ E.coord.symm) w from eq.fderiv_eq]
      exact imm
    · apply (conformalCoordinateDerivatives_iff_dot (sZ.differentiableAt (by simp))).mpr
      rw [eq.fderiv_eq (𝕜 := ℝ)]
      exact (conformalCoordinateDerivatives_iff_dot (sm.differentiableAt (by simp))).mp conf

/-- A holomorphic height coordinate with a differentiated double pole measures
the same coefficient as the third component of the physical map. -/
theorem actual_height_double_pole_of_holomorphic_real_part
    (Y : ℂ → Fin 3 → ℝ) (H : ℂ → ℂ) (b : ℝ)
    (height : ∀ᶠ z in 𝓝[≠] (0:ℂ), Y z 2 = (H z).re + b)
    (hol : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ H z)
    (md : MeromorphicAt (deriv H) 0)
    (od : meromorphicOrderAt (deriv H) 0 = -2) :
    MeromorphicAt (fun z => immersionComplexCoefficient Y z 2) 0 ∧
    meromorphicOrderAt (fun z => immersionComplexCoefficient Y z 2) 0 = -2 := by
  have eq : (fun z => Y z 2) =ᶠ[𝓝[≠] (0:ℂ)] (fun z => b + (H z).re) :=
    height.mono fun z hz => hz.trans (add_comm _ _)
  have coef : (fun z => immersionComplexCoefficient Y z 2) =ᶠ[𝓝[≠] (0:ℂ)] deriv H := by
    filter_upwards [punctured_germ_eventually_local eq,hol] with z h d
    change scalarComplexCoefficient (fun v => Y v 2) z = deriv H z
    calc
      _ = scalarComplexCoefficient (fun v => b + (H v).re) z := by unfold scalarComplexCoefficient; rw [h.fderiv_eq]
      _ = _ := scalarComplexCoefficient_of_real_part d.hasDerivAt b
  exact ⟨md.congr coef.symm,(meromorphicOrderAt_congr coef).trans od⟩

/-- A puncture chart with the actual two double-pole differentials produces
the marked compact model, for the same surface and frame. -/
theorem compactDoublePoles_of_geometricEnd {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M] {X : M → Fin 3 → ℝ}
    (charts : ∀ e ∈ atlas ℂ M, HarmonicImmersionChart X e) (frame : HelicoidSpatialFrame)
    (A : GeometricDoublePoleEnd (frame.homeo ∘ X)) :
    Nonempty (CompactDoublePoleModel X) := by
  let E := A.endChart
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace ℂ M
  let _ := compactifiedEndAtlas E
  let _ := compactifiedEndAtlas_isManifold E A.holomorphic
  let inc := fun x : M => (⟨(x : OnePoint M),OnePoint.coe_ne_infty x⟩ : {q : OnePoint M // q≠OnePoint.infty})
  have onto : Function.Surjective inc := by
    intro q
    obtain ⟨x,h⟩ := OnePoint.ne_infty_iff_exists.mp q.2
    exact ⟨x,Subtype.ext h⟩
  let mark := (OnePoint.isOpenEmbedding_coe.isEmbedding.codRestrict _ OnePoint.coe_ne_infty).toHomeomorphOfSurjective onto
  let S := fun q : OnePoint M => q.elim 0 X
  have eq : frame.homeo ∘ S ∘ E.filledChart.symm =ᶠ[𝓝[≠] (0:ℂ)] (frame.homeo ∘ X) ∘ E.coord.symm := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    change z ≠ 0 at hz
    change frame.homeo ((E.filledInverse z).elim 0 X) = frame.homeo (X (E.coord.symm z))
    simp [PuncturedComplexEnd.filledInverse,hz]
  obtain ⟨co,log⟩ := spatial_equal_germ_end_coefficients eq
  have height := co.fun_comp (fun v : Fin 3 → ℂ => v 2)
  refine ⟨{
    model := OnePoint M
    point := OnePoint.infty
    marking := mark
    spatial := S
    agrees := fun _ => rfl
    isothermal := puncture_finite_isothermal charts E A.holomorphic
    frame := frame
    chart := E.filledChart
    holomorphic := IsManifold.subset_maximalAtlas (show E.filledChart∈atlas ℂ (OnePoint M) from Or.inr rfl)
    end_mem := ?_
    centered := rfl
    height := A.height.congr height.symm
    heightOrder := (meromorphicOrderAt_congr height).trans A.heightOrder
    gauss := A.gauss.congr log.symm
    gaussOrder := (meromorphicOrderAt_congr log).trans A.gaussOrder }⟩
  rintro ⟨x,_,h⟩
  exact OnePoint.coe_ne_infty x h

/-- Interface for a simple pole of complex height supplied in the original
puncture chart: both inputs are measured in that same chart and rigid frame. -/
theorem compactDoublePoles_of_measured_height_and_gauss {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M] {X : M → Fin 3 → ℝ}
    (charts : ∀ e ∈ atlas ℂ M, HarmonicImmersionChart X e) (frame : HelicoidSpatialFrame)
    (E : PuncturedComplexEnd M) (hE : E.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (H : ℂ → ℂ) (b : ℝ)
    (height : ∀ᶠ z in 𝓝[≠] (0:ℂ), frame.homeo (X (E.coord.symm z)) 2 = (H z).re + b)
    (hol : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ H z)
    (md : MeromorphicAt (deriv H) 0)
    (od : meromorphicOrderAt (deriv H) 0 = -2)
    (mg : MeromorphicAt (immersionGaussLogDerivative ((frame.homeo ∘ X) ∘ E.coord.symm)) 0)
    (og : meromorphicOrderAt (immersionGaussLogDerivative ((frame.homeo ∘ X) ∘ E.coord.symm)) 0 = -2) :
    Nonempty (CompactDoublePoleModel X) := by
  obtain ⟨mh,oh⟩ := actual_height_double_pole_of_holomorphic_real_part
    ((frame.homeo ∘ X) ∘ E.coord.symm) H b height hol md od
  exact compactDoublePoles_of_geometricEnd charts frame ⟨E,hE,mh,oh,mg,og⟩

end TwoAxisHelicoid.Paper
