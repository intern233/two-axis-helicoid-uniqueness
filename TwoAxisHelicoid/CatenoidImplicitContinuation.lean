import TwoAxisHelicoid.CatenoidAffineLine
import TwoAxisHelicoid.CatenoidSpatialFoliation
import TwoAxisHelicoid.MinimalAnalyticEquationContinuation

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology ContDiff

theorem catenoidImplicit_analytic (a : ℝ) (P : Fin 3 → ℝ) :
    AnalyticAt ℝ (catenoidImplicit a) P := by
  have first := (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ).analyticAt P
  have second := (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ).analyticAt P
  have third := (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).analyticAt P
  have height : AnalyticAt ℝ (fun Q : Fin 3 → ℝ => Q 2/a) P := by
    simpa only [div_eq_mul_inv,Pi.mul_def,ContinuousLinearMap.proj_apply] using
      third.mul (analyticAt_const (v:=a⁻¹))
  exact ((first.pow 2).add (second.pow 2)).sub
    (analyticAt_const.mul ((Real.analyticAt_cosh.comp (f:=fun Q : Fin 3 → ℝ => Q 2/a) height).pow 2))

theorem catenoidImplicit_of_leaf {P : Fin 3 → ℝ} (inside : P∈CatenoidThinCone) :
    catenoidImplicit (catenoidLeafScale P) P=0 := by
  have leaf := (catenoidScale_data inside.1 inside.2).2.2.2
  change catenoidLeafScale P*Real.cosh (P 2/catenoidLeafScale P)=catenoidSpatialRadius P at leaf
  unfold catenoidImplicit
  rw [←catenoidSpatialRadius_squared,←leaf,mul_pow,sub_self]

/-- Local coincidence with a comparison catenoid forces its actual
implicit equation on the whole connected minimal surface. -/
theorem minimal_catenoid_leaf_continues {M : Type*} [TopologicalSpace M]
    [PreconnectedSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {p : M} {c : Fin 3 → ℝ} (inside : Y p-c∈CatenoidThinCone)
    (constant : ∀ᶠ q in 𝓝 p, catenoidLeafScale (Y q-c)=catenoidLeafScale (Y p-c)) :
    ∀ q, catenoidImplicit (catenoidLeafScale (Y p-c)) (Y q-c)=0 := by
  let a := catenoidLeafScale (Y p-c)
  let G := fun P : Fin 3 → ℝ => catenoidImplicit a (P-c)
  have analytic : AnalyticOnNhd ℝ G univ := fun P _ =>
    (catenoidImplicit_analytic a (P-c)).comp (f:=fun Q : Fin 3 → ℝ => Q-c)
      (analyticAt_id.sub analyticAt_const)
  apply minimal_surface_analytic_equation_continues regular minimal analytic
  have near : ∀ᶠ q in 𝓝 p, Y q-c∈CatenoidThinCone :=
    (continuousY.continuousAt.sub continuousAt_const) (catenoidThinCone_open.mem_nhds inside)
  filter_upwards [near,constant] with q hq equal
  change catenoidImplicit (catenoidLeafScale (Y p-c)) (Y q-c)=0
  rw [←equal]
  exact catenoidImplicit_of_leaf hq

/-- A connected actual minimal surface containing a nonconstant whole
straight line cannot coincide locally with any comparison catenoid.
Thus the nontriviality needed at a critical level is derived from a
genuine geometric condition, rather than added as a local hypothesis. -/
theorem line_bearing_minimal_catenoid_parameter_nonconstant {M : Type*}
    [TopologicalSpace M] [PreconnectedSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {A V : Fin 3 → ℝ} (nonzero : V≠0) (line : ∀ t : ℝ, A+t • V∈range Y)
    {p : M} {c : Fin 3 → ℝ} (inside : Y p-c∈CatenoidThinCone) :
    ¬∀ᶠ q in 𝓝 p, catenoidLeafScale (Y q-c)=catenoidLeafScale (Y p-c) := by
  intro constant
  have all := minimal_catenoid_leaf_continues continuousY regular minimal inside constant
  have onLine (t : ℝ) : catenoidImplicit (catenoidLeafScale (Y p-c)) ((A-c)+t • V)=0 := by
    obtain ⟨q,equal⟩ := line t
    have h := all q
    rw [equal] at h
    simpa only [add_sub_right_comm] using h
  exact nonzero (catenoid_affine_line_direction_eq_zero (catenoidThinCone_actual_leaf inside).1.ne' onLine)

end TwoAxisHelicoid

-- Transitive axiom dependencies are checked in the unified progress audit.
