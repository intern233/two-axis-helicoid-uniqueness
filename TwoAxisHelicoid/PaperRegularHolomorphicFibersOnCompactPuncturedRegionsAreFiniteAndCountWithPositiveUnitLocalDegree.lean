import TwoAxisHelicoid.PlaneDerivativeOrientation
import Mathlib.Analysis.Analytic.IsolatedZeros
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex
open scoped Topology

/-- Compact pieces of a regular fiber admit a finite enumeration with the
actual positive local degree of each of their complex analytic branches. -/
theorem regular_fibers_on_compact_analytic_material_regions_are_finite_with_positive_unit_winding
    (K:Set ℂ)(ck:IsCompact K)(F:ℂ→ℂ)(w:ℂ)(an:AnalyticOnNhd ℂ F K)
    (reg:∀z∈K,F z=w→deriv F z≠0):
    ∃Z:Finset ℂ,(∀z,z∈Z ↔ z∈K ∧ F z=w) ∧ ∀z∈Z,HasPlaneOrientationAt F z 1:=by
  classical
  let E:=K ∩ F ⁻¹' {w}
  have ce:IsClosed E:=an.continuousOn.preimage_isClosed_of_isClosed ck.isClosed isClosed_singleton
  have de:IsDiscrete E:=by
    apply isDiscrete_iff_nhdsNE.mpr
    intro z hz
    have zval:F z=w:=hz.2
    rcases (an z hz.1).eventually_eq_or_eventually_ne (analyticAt_const (v:=w)) with equal|avoid
    · have same:F=ᶠ[𝓝 z] (fun _=>w):=equal
      exact (reg z hz.1 zval (same.deriv_eq.trans (deriv_const _ _))).elim
    · rw [Filter.inf_principal_eq_bot]
      exact avoid.mono (fun x away hx=>away hx.2)
  have fin:E.Finite:=(ck.of_isClosed_subset ce inter_subset_left).finite de
  refine ⟨fin.toFinset,fun z=>fin.mem_toFinset,?_⟩
  intro z hz
  have h:z∈E:=fin.mem_toFinset.mp hz
  have hol:=an z h.1
  have nz:=reg z h.1 h.2
  have hR:=hol.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have pos:0<planeRealJacobian (fderiv ℝ F z):=by
    rw [hR.fderiv]
    change 0 < (1*deriv F z).re*(I*deriv F z).im-(1*deriv F z).im*(I*deriv F z).re
    have sq:=Complex.normSq_pos.mpr nz
    simp only [one_mul,Complex.I_mul_re,Complex.I_mul_im,Complex.normSq_apply] at *
    linarith
  exact hasFDerivAt_positive_local_orientation (hol.differentiableAt.restrictScalars ℝ).hasFDerivAt
    (hol.eventually_analyticAt.mono (fun _ hx=>hx.continuousAt)) pos
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.regular_fibers_on_compact_analytic_material_regions_are_finite_with_positive_unit_winding
