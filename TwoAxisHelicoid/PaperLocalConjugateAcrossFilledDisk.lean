import TwoAxisHelicoid.PaperJointConjugateOperator
import Mathlib.Analysis.Complex.Harmonic.Analytic
import TwoAxisHelicoid.PaperHarmonicChartCrossAction
noncomputable section
namespace TwoAxisHelicoid.Paper
open InnerProductSpace Matrix Complex Set Filter Function Metric Topology
open scoped ContDiff Topology

/-- All three harmonic spatial coordinates have a joint local conjugate
on the full disk, including the filled central point. -/
theorem full_harmonic_disk_conormal_primitive (X : ℂ → RawSpatialCoordinates) {c : ℂ} {r : ℝ}
    (geo : ∀ z ∈ ball c r, (∀ i, HarmonicAt (fun w => X w i) z) ∧
      ConformalCoordinateDerivatives X z ∧ Injective (fderiv ℝ X z)) :
    ∃ G : ℂ → RawSpatialCoordinates, ∀ z ∈ ball c r,
      HasFDerivAt G ((-(rawCrossContinuous (harmonicChartNormal X z))).comp (fderiv ℝ X z)) z := by
  have get (i : Fin 3) := (show HarmonicOnNhd (fun w => X w i) (ball c r) from fun z hz => (geo z hz).1 i).exists_analyticOnNhd_ball_re_eq
  choose f analytic realPart using get
  let G := fun z (i : Fin 3) => (f i z).im
  refine ⟨G,?_⟩
  intro z hz
  have an : AnalyticAt ℝ X z := analyticAt_pi_iff.mpr fun i => (_root_.HarmonicAt.analyticAt ((geo z hz).1 i))
  let D := fderiv ℝ X z
  let H := (-(rawCrossContinuous (harmonicChartNormal X z))).comp D
  let q := fun i : Fin 3 => (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) i).comp H
  have sameD : ContinuousLinearMap.pi q = H := by ext1 v; rfl
  change HasFDerivAt G H z
  rw [←sameD]
  apply hasFDerivAt_pi.mpr
  intro i
  change HasFDerivAt (imCLM ∘ f i) (q i) z
  let L := fderiv ℂ (f i) z
  let T := L.restrictScalars ℝ
  have df : HasFDerivAt (f i) T z := ((analytic i z hz).differentiableAt.hasFDerivAt).restrictScalars ℝ
  have same : reCLM ∘ f i =ᶠ[𝓝 z] (fun w => X w i) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) (fun _ hw => realPart i hw)
  let π := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i
  have reD : reCLM.comp T = π.comp D := ((reCLM.hasFDerivAt.comp z df).congr_of_eventuallyEq same.symm).unique
    (π.hasFDerivAt.comp z an.differentiableAt.hasFDerivAt)
  have imD := imCLM.hasFDerivAt.comp z df
  apply imD.congr_fderiv
  ext1 v
  have re := congrArg (fun H : ℂ →L[ℝ] ℝ => H (I*v)) reD
  change (T (I*v)).re = D (I*v) i at re
  have cm : T (I*v) = I*T v := L.map_smul I v
  rw [cm,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub] at re
  change (T v).im = -((harmonicChartNormal X z ⨯₃ D v) i)
  rw [harmonic_chart_cross_normal_action an (geo z hz).2.1 (geo z hz).2.2 v]
  linarith only [re]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.full_harmonic_disk_conormal_primitive

