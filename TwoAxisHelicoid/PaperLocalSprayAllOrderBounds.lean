import TwoAxisHelicoid.PaperLocalSprayProlongation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped ContDiff Topology unitInterval
universe u
variable {ι : Type*} {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

private theorem spatial_jet_bound (x : ι → P) (n : ℕ) :
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (F : ι → ℝ × P → E), JetControlledLocalOrbits F x →
      ∃ B : ℝ, ∀ (i : ι) (t : I), ‖iteratedFDeriv ℝ n (fun z => F i (t,z)) (x i)‖ ≤ B := by
  induction n with
  | zero =>
    intro E _ _ _ F h
    simpa only [norm_iteratedFDeriv_zero] using h.bounded
  | succ n ih =>
    intro E _ _ _ F h
    obtain ⟨B,bound⟩ := ih (fun i => spatialOperatorFamily (F i)) h.prolong
    let L := ContinuousLinearMap.snd ℝ E (P →L[ℝ] E)
    refine ⟨‖L‖*B,fun i t => ?_⟩
    let slice := fun z : P => F i ((t:ℝ),z)
    let up := fun z : P => spatialOperatorFamily (F i) ((t:ℝ),z)
    have cs : ContDiffAt ℝ ∞ (fun z : P => ((t:ℝ),z)) (x i) := contDiffAt_const.prodMk contDiffAt_id
    have reg := h.regular i t
    have smoothUp : ContDiffAt ℝ ∞ up (x i) := (spatialOperatorFamily_smoothAt _ reg.self_of_nhds).comp _ cs
    have eq : (L ∘ up) =ᶠ[𝓝 (x i)] fderiv ℝ slice := by
      filter_upwards [cs.continuousAt.tendsto.eventually reg] with z sz
      exact spatialOperatorFamily_slice _ (sz.differentiableAt (by simp))
    have hL := L.norm_iteratedFDeriv_comp_left (n := n) smoothUp (by simp)
    rw [(eq.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds, norm_iteratedFDeriv_fderiv] at hL
    exact hL.trans (mul_le_mul_of_nonneg_left (bound i t) (norm_nonneg _))

/-- Uniform spatial jets of fixed-time flow maps along arbitrary families of
physical trajectories. At every time the representing vector field can be
chosen anew; no bounds on the size of the coordinate neighborhoods occur. -/
theorem JetControlledLocalOrbits.all_order {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : ι → ℝ × P → E} {x : ι → P} (h : JetControlledLocalOrbits F x) :
    UniformSmoothJetsAt (fun a : ι × I => fun z => F a.1 (a.2,z)) (fun a => x a.1) := by
  refine ⟨fun a => (h.regular a.1 a.2).self_of_nhds.comp _ (contDiffAt_const.prodMk contDiffAt_id),fun n => ?_⟩
  obtain ⟨B,b⟩ := spatial_jet_bound x n F h
  exact ⟨B,fun a => b a.1 a.2⟩

#print axioms JetControlledLocalOrbits.all_order
end TwoAxisHelicoid.Paper
