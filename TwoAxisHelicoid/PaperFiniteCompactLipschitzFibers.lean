import TwoAxisHelicoid.PaperLipschitzRealFiberSlicing
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter MeasureTheory Measure Topology
open scoped NNReal ENNReal

/-- Almost every fibre of a Lipschitz real coordinate is discrete, so
its intersection with every compact parameter set is finite. -/
theorem ae_finite_compact_real_lipschitz_fibers {f:ℝ→ℝ} {K:ℝ≥0} (lip:LipschitzWith K f) :
    ∀ᵐ t:ℝ, ∀ B:Set ℝ, IsCompact B → (B ∩ f ⁻¹' {t}).Finite := by
  let N := {x : ℝ | ¬ DifferentiableAt ℝ f x}
  let C := {x : ℝ | DifferentiableAt ℝ f x ∧ deriv f x = 0}
  have n0 : volume N = 0 := ae_iff.mp (lip.ae_differentiableAt (μ := volume))
  have bN : volume (f '' N) = 0 := by
    have est := lip.hausdorffMeasure_image_le (d := 1) (by norm_num) N
    rw [hausdorffMeasure_real,n0,mul_zero] at est
    exact nonpos_iff_eq_zero.mp est
  have bC : volume (f '' C) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => 0)
    · intro x hx
      have der := hx.1.hasDerivAt
      rw [hx.2] at der
      exact (by simpa using der.hasFDerivAt : HasFDerivAt f 0 x).hasFDerivWithinAt
    · intro x _
      simp
  have notN : ∀ᵐ t : ℝ, t ∉ f '' N := by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using bN
  have notC : ∀ᵐ t : ℝ, t ∉ f '' C := by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using bC
  filter_upwards [notN,notC] with t hn hc
  have disc : IsDiscrete (f ⁻¹' {t}) := by
    apply isDiscrete_iff_nhdsNE.mpr
    intro x hx
    have eq : f x = t := hx
    have differentiable : DifferentiableAt ℝ f x := by
      by_contra h
      exact hn ⟨x,h,eq⟩
    have nonzero : deriv f x ≠ 0 := fun h => hc ⟨x,⟨differentiable,h⟩,eq⟩
    rw [inf_principal_eq_bot]
    exact differentiable.hasDerivAt.eventually_ne nonzero
  intro B compact
  let D:=B∩f ⁻¹' {t}
  have hD : IsCompact D := compact.inter_right (isClosed_singleton.preimage lip.continuous)
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let : DiscreteTopology D := isDiscrete_iff_discreteTopology.mp (disc.mono inter_subset_right)
  let : Finite D := finite_of_compact_of_discrete
  exact Set.toFinite D
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.ae_finite_compact_real_lipschitz_fibers
