import TwoAxisHelicoid.RegularCutHalfPlaneCharts
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped ContDiff Topology

/-- The regular real height has a true parametrized level arc with nonzero
velocity, continuous throughout one open interval around the basepoint. -/
theorem regular_real_height_has_actual_level_arc {h : ℂ → ℝ} {c : ℂ}
    (smooth : ContDiffAt ℝ ∞ h c) (regular : ∃ v, fderiv ℝ h c v ≠ 0) :
    ∃ γ : ℝ → ℂ, γ 0 = c ∧ DifferentiableAt ℝ γ 0 ∧ deriv γ 0 ≠ 0 ∧
      ∃ δ : ℝ, 0 < δ ∧ ContinuousOn γ (ball 0 δ) ∧ ∀ t∈ball 0 δ, h (γ t) = h c := by
  obtain ⟨e,src,coord,ce,back⟩ := regular_real_level_coordinate smooth regular
  let a := fun t : ℝ => ((e c).1,(e c).2+t)
  have a0 : a 0 = e c := by simp [a]
  have ca : Continuous a := continuous_const.prodMk (continuous_const.add continuous_id)
  have da : HasDerivAt a (0,1) 0 :=
    (hasDerivAt_const 0 (e c).1).prodMk ((hasDerivAt_id 0).const_add (e c).2)
  have atgt : a ⁻¹' e.target ∈ 𝓝 0 := ca.continuousAt.preimage_mem_nhds (a0.symm ▸ e.open_target.mem_nhds (e.map_source src))
  obtain ⟨δ,dp,D⟩ := Metric.mem_nhds_iff.mp atgt
  let γ := e.symm ∘ a
  have γ0 : γ 0 = c := (congrArg e.symm a0).trans (e.left_inv src)
  have Dγ : DifferentiableAt ℝ γ 0 := (a0.symm ▸ back.differentiableAt (by simp)).comp 0 da.differentiableAt
  have germ : e ∘ γ =ᶠ[𝓝 0] a := eventually_of_mem atgt fun t ht => e.right_inv ht
  have nv : deriv γ 0 ≠ 0 := by
    intro zero
    have product := ((γ0.symm ▸ ce.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 Dγ.hasDerivAt)
    have da2 := product.congr_of_eventuallyEq germ.symm
    have vel := da2.unique da
    rw [zero,map_zero] at vel
    have impossible := congrArg Prod.snd vel
    norm_num at impossible
  refine ⟨γ,γ0,Dγ,nv,δ,dp,e.continuousOn_symm.comp ca.continuousOn D,?_⟩
  intro t ht
  rw [←coord (γ t),show e (γ t) = a t from e.right_inv (D ht)]
  exact coord c
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.regular_real_height_has_actual_level_arc
