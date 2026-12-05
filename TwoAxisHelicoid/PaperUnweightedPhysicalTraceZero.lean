import TwoAxisHelicoid.PaperIdealAngularHessianTraceBound

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology MeasureTheory InnerProductSpace Laplacian
open scoped Topology ContDiff

/-- Away from the ends of a proper harmonic chart the physical area has
exactly zero first variation on compact gradient vector fields. -/
theorem actual_parameter_unweighted_hessian_trace_integrable_zero
    {Y:Type*} [TopologicalSpace Y] (d:OpenPartialHomeomorph Y ℂ)
    (Z:Y→E3) (proper:IsProperMap Z) (reg:ContDiffOn ℝ ∞ (Z ∘ d.symm) d.target)
    (harm:∀z∈d.target,(Δ (Z ∘ d.symm)) z=0)
    (ψ:E3→ℝ) (sm:ContDiff ℝ ∞ ψ) (cp:HasCompactSupport ψ) (inside:Z ⁻¹' tsupport ψ⊆d.source):
    let X:=Z ∘ d.symm
    let D:=fun z:ℂ=>fderiv ℝ X z
    let H:=fun z:ℂ=>fderiv ℝ (fderiv ℝ ψ) (X z)
    let T:=fun z:ℂ=>H z (D z 1) (D z 1)+H z (D z I) (D z I)
    IntegrableOn T d.target ∧ (∫z in d.target,T z)=0 := by
  intro X D H T
  obtain ⟨f,sf,cf,supp,agree,_⟩:=compact_physical_test_extension_in_open_parameter d Z proper reg ψ sm cp inside
  have point(z:ℂ)(hz:z∈d.target):(Δ f) z=T z:=by
    have germ:f=ᶠ[𝓝 z]ψ ∘ X:=Filter.mem_of_superset (d.open_target.mem_nhds hz) (fun w hw=>agree w hw)
    exact (laplacian_congr_nhds germ).self_of_nhds.trans
      (smooth_spatial_test_laplacian_on_harmonic_parameter (reg.contDiffAt (d.open_target.mem_nhds hz)) (harm z hz) sm)
  have ds{g:ℂ→ℝ}(sg:ContDiff ℝ ∞ g)(v:ℂ):ContDiff ℝ ∞ (planePartial v g):=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (sg.fderiv_right (m:=∞) (by simp))
  have eq:(Δ f)=fun z=>planePartial 1 (planePartial 1 f) z+planePartial I (planePartial I f) z:=
    funext fun _=>smooth_plane_laplacian_in_two_directions sf.contDiffAt
  have integ:Integrable (Δ f) volume:=by
    rw [eq]
    apply ((ds (ds sf 1) 1).continuous.add (ds (ds sf I) I).continuous).integrable_of_hasCompactSupport
    exact ((cf.fderiv_apply ℝ (1:ℂ)).fderiv_apply ℝ (1:ℂ)).add ((cf.fderiv_apply ℝ I).fderiv_apply ℝ I)
  refine ⟨integ.integrableOn.congr_fun point d.open_target.measurableSet,?_⟩
  calc
    (∫z in d.target,T z)=∫z in d.target,(Δ f) z :=
      setIntegral_congr_fun (g:=Δ f) d.open_target.measurableSet (fun z hz=>(point z hz).symm)
    _=∫z,(Δ f) z:=by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      have germ:f=ᶠ[𝓝 z](fun _=>0):=notMem_tsupport_iff_eventuallyEq.mp (fun h=>hz (supp h))
      rw [(laplacian_congr_nhds germ).self_of_nhds]
      simp
    _=0:=by simpa using plane_smooth_compact_test_green_identity f (fun _=>1) sf contDiff_const cf
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_parameter_unweighted_hessian_trace_integrable_zero
