import TwoAxisHelicoid.PaperIdealAngularHessianTraceBound
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology MeasureTheory InnerProductSpace Laplacian
open scoped Topology ContDiff
theorem actual_parameter_angular_hessian_trace_integrable
    {Y:Type*} [TopologicalSpace Y] (d:OpenPartialHomeomorph Y ℂ)
    (Z:Y→E3) (proper:IsProperMap Z) (reg:ContDiffOn ℝ ∞ (Z ∘ d.symm) d.target)
    (harm:∀z∈d.target,(Δ (Z ∘ d.symm)) z=0)
    (ψ:E3→ℝ) (sm:ContDiff ℝ ∞ ψ) (cp:HasCompactSupport ψ) (inside:Z ⁻¹' tsupport ψ⊆d.source)
    (η:ℂ→ℝ) (se:ContDiff ℝ ∞ η) (ce:HasCompactSupport η):
    let X:=Z ∘ d.symm
    let D:=fun z:ℂ=>fderiv ℝ X z
    let H:=fun z:ℂ=>fderiv ℝ (fderiv ℝ ψ) (X z)
    IntegrableOn (fun z=>η z*(H z (D z 1) (D z 1)+H z (D z I) (D z I))) d.target:=by
  intro X D H
  obtain ⟨f,sf,_,_,agree,_⟩:=compact_physical_test_extension_in_open_parameter d Z proper reg ψ sm cp inside
  have ds{g:ℂ→ℝ}(sg:ContDiff ℝ ∞ g)(v:ℂ):ContDiff ℝ ∞ (planePartial v g):=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (sg.fderiv_right (m:=∞) (by simp))
  have lc:Continuous (Δ f):=by
    have eq:(Δ f)=fun z=>planePartial 1 (planePartial 1 f) z+planePartial I (planePartial I f) z:=
      funext fun _=>smooth_plane_laplacian_in_two_directions sf.contDiffAt
    rw [eq];exact (ds (ds sf 1) 1).continuous.add (ds (ds sf I) I).continuous
  have all:Integrable (fun z=>η z*(Δ f) z) volume:=(se.continuous.mul lc).integrable_of_hasCompactSupport ce.mul_right
  apply all.integrableOn.congr_fun _ d.open_target.measurableSet
  intro z hz
  have germ:f=ᶠ[𝓝 z]ψ ∘ X:=Filter.mem_of_superset (d.open_target.mem_nhds hz) (fun w hw=>agree w hw)
  change η z*(Δ f) z=_
  rw [(laplacian_congr_nhds germ).self_of_nhds]
  rw [smooth_spatial_test_laplacian_on_harmonic_parameter (reg.contDiffAt (d.open_target.mem_nhds hz)) (harm z hz) sm]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_parameter_angular_hessian_trace_integrable
