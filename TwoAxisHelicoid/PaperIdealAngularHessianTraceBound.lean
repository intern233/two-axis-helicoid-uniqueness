import TwoAxisHelicoid.PaperPhysicalCompactTestInIdealParameter
import TwoAxisHelicoid.PaperSmoothSpatialTestLaplacian
import TwoAxisHelicoid.PaperAngularTestUniformGreenBound
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology MeasureTheory InnerProductSpace Laplacian
open scoped Topology ContDiff
/-- A proper physical map in an actual harmonic chart has uniformly bounded
two-direction Hessian action. The bound uses neither its physical area nor
the size of any spatial derivative of the parameter. -/
theorem actual_parameter_uniform_angular_hessian_trace
    {Y:Type*} [TopologicalSpace Y] (d:OpenPartialHomeomorph Y ℂ)
    (Z:Y→E3) (proper:IsProperMap Z) (reg:ContDiffOn ℝ ∞ (Z ∘ d.symm) d.target)
    (harm:∀z∈d.target,(Δ (Z ∘ d.symm)) z=0)
    (ψ:E3→ℝ) (sm:ContDiff ℝ ∞ ψ) (cp:HasCompactSupport ψ) (inside:Z ⁻¹' tsupport ψ⊆d.source)
    (b:ℝ) (bd:∀y,|ψ y|≤b) (η:ℂ→ℝ) (se:ContDiff ℝ ∞ η) (ce:HasCompactSupport η):
    let X:=Z ∘ d.symm
    let D:=fun z:ℂ=>fderiv ℝ X z
    let H:=fun z:ℂ=>fderiv ℝ (fderiv ℝ ψ) (X z)
    |∫z in d.target,η z*(H z (D z 1) (D z 1)+H z (D z I) (D z I))|≤b*∫z,|(Δ η) z|:=by
  intro X D H
  obtain ⟨f,sf,cf,supp,agree,off⟩:=compact_physical_test_extension_in_open_parameter d Z proper reg ψ sm cp inside
  have point(z:ℂ)(hz:z∈d.target):(Δ f) z=H z (D z 1) (D z 1)+H z (D z I) (D z I):=by
    have germ:f=ᶠ[𝓝 z]ψ ∘ X:=Filter.mem_of_superset (d.open_target.mem_nhds hz) (fun w hw=>agree w hw)
    exact (laplacian_congr_nhds germ).self_of_nhds.trans
      (smooth_spatial_test_laplacian_on_harmonic_parameter (reg.contDiffAt (d.open_target.mem_nhds hz)) (harm z hz) sm)
  have eq:(∫z in d.target,η z*(H z (D z 1) (D z 1)+H z (D z I) (D z I)))=∫z,η z*(Δ f) z:=by
    trans ∫z in d.target,η z*(Δ f) z
    · exact setIntegral_congr_fun d.open_target.measurableSet (fun z hz=>by rw [point z hz])
    · apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      have germ:f=ᶠ[𝓝 z](fun _=>0):=notMem_tsupport_iff_eventuallyEq.mp (fun h=>hz (supp h))
      rw [(laplacian_congr_nhds germ).self_of_nhds]
      simp
  rw [eq]
  apply compact_angular_test_uniform_green_bound η se ce b f sf cf
  intro z
  by_cases iz:z∈d.target
  · rw [agree z iz];exact bd _
  · rw [off z iz,abs_zero];exact (abs_nonneg (ψ 0)).trans (bd 0)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_parameter_uniform_angular_hessian_trace
