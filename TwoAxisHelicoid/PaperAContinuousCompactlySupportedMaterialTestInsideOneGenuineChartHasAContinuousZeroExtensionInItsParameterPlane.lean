import TwoAxisHelicoid.PaperCompactParameterTestExtension
noncomputable section
namespace TwoAxisHelicoid.Paper
open Function Set Filter Manifold Topology
open scoped Manifold ContDiff Topology

/-- Pull a compactly supported scalar test to a local diffeomorphism's parameter
and extend it by zero without creating support on the chart boundary. -/
theorem continuous_compact_material_tests_in_a_genuine_chart_pull_back_by_zero_with_controlled_support
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {f : M → ℝ} (cf : Continuous f) (compact : HasCompactSupport f)
    (values : ∀ p, f p ∈ Icc 0 1) (inside : tsupport f ⊆ Φ.target) :
    ∃ F : ℂ → ℝ, Continuous F ∧ HasCompactSupport F ∧ tsupport F ⊆ Φ.symm '' tsupport f ∧
      EqOn F (f ∘ Φ) Φ.source ∧ ∀ z, F z ∈ Icc 0 1 := by
  classical
  let F := Φ.source.indicator (f ∘ Φ)
  let K := Φ.symm '' tsupport f
  have ck : IsCompact K := compact.isCompact.image_of_continuousOn (Φ.symm.contMDiffOn_toFun.continuousOn.mono inside)
  have off (z:ℂ) (miss:z∉K) : F z=0 := by
    by_cases zs : z∈Φ.source
    · rw [show F z=f (Φ z) from indicator_of_mem zs _]
      exact image_eq_zero_of_notMem_tsupport (fun h=>miss ⟨Φ z,h,Φ.left_inv' zs⟩)
    · exact indicator_of_notMem zs _
  have supp : tsupport F ⊆ K := closure_minimal (fun z hz => by
    by_contra miss
    exact hz (off z miss)) ck.isClosed
  refine ⟨F,?_,ck.of_isClosed_subset (isClosed_tsupport _) supp,supp,fun _ hz=>indicator_of_mem hz _,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro z
    by_cases zs : z∈Φ.source
    · apply (cf.continuousAt.comp (Φ.contMDiffOn_toFun.continuousOn.continuousAt (Φ.open_source.mem_nhds zs))).congr
      exact eventuallyEq_of_mem (Φ.open_source.mem_nhds zs) fun w hw=>(indicator_of_mem hw _).symm
    · have zz : z∉K := by rintro ⟨p,ps,rfl⟩; exact zs (Φ.symm.map_source' (inside ps))
      exact continuousAt_const.congr (eventuallyEq_of_mem (ck.isClosed.isOpen_compl.mem_nhds zz) fun w hw=>(off w hw).symm)
  · intro z
    by_cases h : z∈Φ.source
    · simpa only [F,indicator_of_mem h,comp_apply] using values (Φ z)
    · simp [F,indicator_of_notMem h]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.continuous_compact_material_tests_in_a_genuine_chart_pull_back_by_zero_with_controlled_support
