import TwoAxisHelicoid.PaperLocalSprayAllOrderBounds
import TwoAxisHelicoid.PaperPhysicalChartInverseFamily
import TwoAxisHelicoid.PaperGeodesicPhaseTransition

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped ContDiff Topology unitInterval
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

def radialPhysicalPhase (Z : ℂ→H) (q : ℝ × ℂ) : H × H :=
  (Z (q.1 • q.2), fderiv ℝ Z (q.1 • q.2) q.2)

theorem radialPhysicalPhase_smooth {Z : ℂ→H} {q : ℝ × ℂ} (sm : ContDiffAt ℝ ∞ Z (q.1 • q.2)) :
    ContDiffAt ℝ ∞ (radialPhysicalPhase Z) q := by
  have p : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => q.1 • q.2) q := contDiffAt_fst.smul contDiffAt_snd
  exact (sm.comp q p).prodMk (((sm.fderiv_right (m:=∞) (by simp)).comp q p).clm_apply contDiffAt_snd)

theorem radialPhysicalPhase_ode {Z : ℂ→H} {q : ℝ × ℂ} {V : H × H→H × H}
    (sm : ContDiffAt ℝ ∞ Z (q.1 • q.2))
    (ode : let α := fun t : ℝ => Z (t • q.2)
      HasDerivAt (curvePhase α) (V (curvePhase α q.1)) q.1) :
    fderiv ℝ (radialPhysicalPhase Z) q (1,0) = V (radialPhysicalPhase Z q) := by
  let p : ℝ → ℝ × ℂ := fun t => (t,q.2)
  let α := fun t : ℝ => Z (t • q.2)
  have dp : HasDerivAt p (1,0) q.1 := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have d := ((radialPhysicalPhase_smooth sm).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.1 dp
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight q.2
  have dL (t : ℝ) : HasDerivAt (fun r : ℝ => r • q.2) q.2 t := by
    have e : L 1 = q.2 := by simp [L]
    exact (L.hasFDerivAt.hasDerivAt (x:=t)).congr_deriv e
  have ct := (dL q.1).continuousAt
  have near := ct.tendsto.eventually ((sm.of_le (show (1:ℕ∞ω)≤∞ by simp)).eventually (by simp))
  have eq : curvePhase α =ᶠ[𝓝 q.1] (radialPhysicalPhase Z) ∘ p := by
    filter_upwards [near] with t ht
    exact Prod.ext rfl (((ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (dL t)).deriv)
  exact ((d.congr_of_eventuallyEq eq).unique ode).trans (congrArg V eq.eq_of_nhds)

theorem radialPhysicalPhase_initial_jets [FiniteDimensional ℝ H] {ι : Type*}
    (Z : ι→ℂ→H) (x : ι→ℂ) (hx : ∃ B, ∀ i, ‖x i‖≤B)
    (hZ : ∃ B, ∀ i, ‖Z i 0‖≤B) (hd : ∃ B, ∀ i, ‖fderiv ℝ (Z i) 0‖≤B) :
    UniformSmoothJetsAt (fun i z => radialPhysicalPhase (Z i) (0,z)) x := by
  obtain ⟨B,b⟩ := hx
  obtain ⟨A,a⟩ := hZ
  obtain ⟨D,d⟩ := hd
  have first := uniform_constant_family_jets (fun i => Z i 0) x a
  have linear := uniform_constant_family_jets (fun i => fderiv ℝ (Z i) 0) x d
  have z := UniformSmoothJetsAt.fixed (id : ℂ→ℂ) contDiff_id b
  simpa only [radialPhysicalPhase,zero_smul,id_eq] using first.prodMk (linear.applyMap z)

theorem radialPhysicalPhase_endpoint_jets [FiniteDimensional ℝ H] {ι : Type*} (Z : ι→ℂ→H) (x : ι→ℂ)
    (h : JetControlledLocalOrbits (fun i => radialPhysicalPhase (Z i)) x) : UniformSmoothJetsAt Z x := by
  let τ := fun i : ι => (i,(1:I))
  let L := ContinuousLinearMap.fst ℝ H H
  have all := (h.all_order.reindex τ).postcomp L L.contDiff
  apply all.congr
  intro i
  exact Eventually.of_forall (fun z => by simp [τ,L,radialPhysicalPhase,comp_apply])

#print axioms radialPhysicalPhase_ode
#print axioms radialPhysicalPhase_endpoint_jets
end TwoAxisHelicoid.Paper

