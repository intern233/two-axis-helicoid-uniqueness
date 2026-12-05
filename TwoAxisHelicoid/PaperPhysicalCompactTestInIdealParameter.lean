import TwoAxisHelicoid.PaperBlowdownUniformCollarLocalization
import TwoAxisHelicoid.PaperIdealAnglePlaneGreenIdentity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Topology MeasureTheory
open scoped Topology ContDiff
/-- Pull a physical test function back through the actual open end coordinate
and extend by zero. Properness and inclusion of the entire physical support
in the chart give a genuine compactly supported smooth test in the plane. -/
theorem compact_physical_test_extension_in_open_parameter
    {Y:Type*} [TopologicalSpace Y] (d:OpenPartialHomeomorph Y ℂ)
    (Z:Y→E3) (proper:IsProperMap Z) (reg:ContDiffOn ℝ ∞ (Z ∘ d.symm) d.target)
    (ψ:E3→ℝ) (sm:ContDiff ℝ ∞ ψ) (cp:HasCompactSupport ψ) (inside:Z ⁻¹' tsupport ψ⊆d.source):
    ∃f:ℂ→ℝ,ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f⊆d.target ∧
      (∀z∈d.target,f z=ψ (Z (d.symm z))) ∧ (∀z∉d.target,f z=0):=by
  classical
  let K:=Z ⁻¹' tsupport ψ
  let B:=d '' K
  have bk:IsCompact B:=(proper.isCompact_preimage cp).image_of_continuousOn (d.continuousOn.mono inside)
  have sub:B⊆d.target:=by rintro y ⟨p,hp,rfl⟩;exact d.map_source (inside hp)
  let f:=d.target.indicator (ψ ∘ Z ∘ d.symm)
  have agrees:EqOn f (ψ ∘ Z ∘ d.symm) d.target:=fun z hz=>indicator_of_mem hz _
  have van(z:ℂ)(hz:z∉B):f z=0:=by
    by_cases inU:z∈d.target
    · rw [agrees inU]
      change ψ (Z (d.symm z))=0
      apply image_eq_zero_of_notMem_tsupport
      intro mem
      exact hz ⟨d.symm z,mem,d.right_inv inU⟩
    · exact indicator_of_notMem inU _
  have support:tsupport f⊆B:=closure_minimal (fun z (nz:f z≠0)=>by_contra fun h=>nz (van z h)) bk.isClosed
  refine ⟨f,contDiff_iff_contDiffAt.mpr ?_,HasCompactSupport.intro bk van,support.trans sub,agrees,?_⟩
  · intro z
    by_cases iz:z∈d.target
    · exact (sm.contDiffAt.comp z (reg.contDiffAt (d.open_target.mem_nhds iz))).congr_of_eventuallyEq
        (agrees.eventuallyEq_of_mem (d.open_target.mem_nhds iz))
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp (fun h=>iz (sub (support h))))
  · intro z hz;exact indicator_of_notMem hz _
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_physical_test_extension_in_open_parameter
