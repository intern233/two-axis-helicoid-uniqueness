import TwoAxisHelicoid.PaperProlongedSprayJets

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped ContDiff Topology unitInterval

variable {ι P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A spatial family of trajectories. Its local vector field may depend on both
the orbit and the visited point. The ODE must hold on a genuine joint germ in
space and time so that spatial variation is licensed by the hypotheses. -/
structure JetControlledLocalOrbits (F : ι → ℝ × P → E) (x : ι → P) : Prop where
  regular : ∀ (i : ι) (t : I), ∀ᶠ y in 𝓝 ((t:ℝ),x i), ContDiffAt ℝ ∞ (F i) y
  bounded : ∃ B : ℝ, ∀ (i : ι) (t : I), ‖F i (t,x i)‖ ≤ B
  initial : UniformSmoothJetsAt (fun i z => F i (0,z)) x
  localFields : ∃ V : ι × I → E → E,
    UniformSmoothJetsAt V (fun a => F a.1 (a.2,x a.1)) ∧
    ∀ a : ι × I, ∀ᶠ y in 𝓝 ((a.2:ℝ),x a.1), fderiv ℝ (F a.1) y (1,0) = V a (F a.1 y)

theorem JetControlledLocalOrbits.first_bound {F : ι → ℝ × P → E} {x : ι → P}
    (h : JetControlledLocalOrbits F x) :
    ∃ B : ℝ, ∀ (i : ι) (t : I), ‖(spatialOperatorFamily (F i) (t,x i)).2‖ ≤ B := by
  obtain ⟨V,jV,odes⟩ := h.localFields
  obtain ⟨K,bK⟩ := jV.fderiv.bounded_values
  obtain ⟨D,bD⟩ := h.initial.fderiv.bounded_values
  let L := max K 0
  let d := max D 0
  refine ⟨d*Real.exp L,fun i t => ?_⟩
  have bound := spatial_fderiv_bound_along_orbit (F i) (x := x i) (a := 0) (b := 1)
    (K := L) (D := d) (fun s hs => (h.regular i ⟨s,hs⟩).self_of_nhds)
    (fun s hs => by
      let a : ι × I := (i,⟨s,hs.1,hs.2.le⟩)
      exact ⟨V a,(jV.smooth a).differentiableAt (by simp),(bK a).trans (le_max_left _ _),odes a⟩)
    (by
      have ds : DifferentiableAt ℝ (F i) ((0:ℝ),x i) := (h.regular i 0).self_of_nhds.differentiableAt (by simp)
      rw [spatialOperatorFamily_slice _ ds]
      exact (bD i).trans (le_max_left _ _)) (t:ℝ) t.2
  rw [gronwallBound_ε0,sub_zero] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_of_le_one_right (le_max_right K 0) t.2.2)) (le_max_right D 0))

theorem JetControlledLocalOrbits.prolong [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]
    {F : ι → ℝ × P → E} {x : ι → P} (h : JetControlledLocalOrbits F x) :
    JetControlledLocalOrbits (fun i => spatialOperatorFamily (F i)) x := by
  obtain ⟨A,hA⟩ := h.first_bound
  obtain ⟨B,hB⟩ := h.bounded
  have state (i : ι) (t : I) : ‖spatialOperatorFamily (F i) (t,x i)‖ ≤ max B A :=
    max_le_max (hB i t) (hA i t)
  refine ⟨fun i t => (h.regular i t).mono fun y sy => spatialOperatorFamily_smoothAt _ sy,
    ⟨max B A,state⟩,?_,?_⟩
  · apply (h.initial.prodMk h.initial.fderiv).congr
    intro i
    have cs : ContinuousAt (fun z : P => ((0:ℝ),z)) (x i) := continuousAt_const.prodMk continuousAt_id
    have he := cs.tendsto.eventually (h.regular i 0)
    filter_upwards [he] with z sz
    exact Prod.ext rfl (spatialOperatorFamily_slice _ (sz.differentiableAt (by simp)))
  · obtain ⟨V,jV,ode⟩ := h.localFields
    let q := fun (a : ι × I) => spatialOperatorFamily (F a.1) (a.2,x a.1)
    refine ⟨fun a => spatialOperatorField (P := P) (V a),
      spatialOperatorField_uniform_jets V q jV ⟨max B A,fun a => state a.1 a.2⟩,?_⟩
    intro a
    have sv := ((jV.smooth a).of_le (show (1:ℕ∞ω)≤∞ by simp)).eventually (by simp)
    have near := (h.regular a.1 a.2).self_of_nhds.continuousAt.tendsto.eventually sv
    filter_upwards [h.regular a.1 a.2,near,(ode a).eventually_nhds] with y sy vy oy
    exact spatialOperatorFamily_satisfies_ode (F a.1) (V a) sy (vy.differentiableAt (by simp)) oy

#print axioms JetControlledLocalOrbits.first_bound
#print axioms JetControlledLocalOrbits.prolong
end TwoAxisHelicoid.Paper
