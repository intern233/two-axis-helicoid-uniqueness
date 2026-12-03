import TwoAxisHelicoid.EmbeddedSurfaceParameterDiffeomorph

noncomputable section
namespace TwoAxisHelicoid.Paper
open Function Set Filter Manifold Topology
open scoped Manifold ContDiff Topology
open DifferentialGeometry

/-- A compactly supported test in a genuine parameter is the pullback
of a globally smooth test. Its support remains in the actual image of
the prescribed compact set, also at the boundary of the chart. -/
theorem compact_parameter_test_extension {M:Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (q:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {φ:ℂ→ℝ} (smooth:ContDiff ℝ ∞ φ) (compact:HasCompactSupport φ)
    (sub:tsupport φ ⊆ q.source) :
    ∃ ψ:M→ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ q '' tsupport φ ∧ EqOn (ψ ∘ q) φ q.source := by
  classical
  let K:=q '' tsupport φ
  let ψ:=q.target.indicator (φ ∘ q.symm)
  have ck:IsCompact K:=compact.image_of_continuousOn (q.contMDiffOn_toFun.continuousOn.mono sub)
  have off (p:M) (hp:p∉K):ψ p=0 := by
    by_cases ht:p∈q.target
    · have out:q.symm p∉tsupport φ:=fun h=>hp ⟨_,h,q.right_inv' ht⟩
      exact (indicator_of_mem ht _).trans (show φ (q.symm p)=0 from image_eq_zero_of_notMem_tsupport out)
    · exact indicator_of_notMem ht _
  have ss:tsupport ψ ⊆ K:=closure_minimal (fun p hp=>by
    by_contra hn
    exact hp (off p hn)) ck.isClosed
  refine ⟨ψ,?_,ck.of_isClosed_subset (isClosed_tsupport _) ss,ss,?_⟩
  · intro p
    by_cases h:p∈q.target
    · have s:=smooth.contMDiff.contMDiffAt.comp p
          (q.symm.contMDiffOn_toFun.contMDiffAt (q.open_target.mem_nhds h))
      apply s.congr_of_eventuallyEq
      exact eventuallyEq_of_mem (q.open_target.mem_nhds h) fun _ hy=>indicator_of_mem hy _
    · have outside:p∉K:=by
        rintro ⟨z,hz,rfl⟩
        exact h (q.map_source' (sub hz))
      exact contMDiffAt_const.congr_of_eventuallyEq
        (eventuallyEq_of_mem (ck.isClosed.isOpen_compl.mem_nhds outside) fun _ hy=>off _ hy)
  · intro z hz
    change q.target.indicator (φ ∘ q.symm) (q z)=φ z
    exact (indicator_of_mem (q.map_source' hz) _).trans (congrArg φ (q.left_inv' hz))

end TwoAxisHelicoid.Paper
