import TwoAxisHelicoid.PaperCoercivePrimitiveFillsOriginalAtlas
import TwoAxisHelicoid.PaperPhysicalProjectionHyperplaneLimit
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric
open scoped Topology Manifold ContDiff

/-- If the paper's actual prescribed conformal compactification fails,
one fixed triple of physical end primitives has limiting directions in
every complex hyperplane. The witnesses are actual original surface
points and the chosen scalar primitive, before normalization, has a finite limit. -/
theorem raw_no_conformal_fill_meets_every_complex_hyperplane {M:Set E3}
    (hM:IsEmbeddedMinimalPuncturedTorus M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M)) :
    letI:=S
    ∃K:Set M,IsCompact K ∧ ∃Z:M→Fin 3→ℂ, (∀p k,(Z p k).re=p.val k) ∧
      (∀k,∀p∉K,ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ) ω (fun q=>Z q k) p ∧
        HasDerivAt ((fun q=>Z q k) ∘ (chartAt ℂ p).symm)
          (immersionComplexCoefficient ((fun x:M=>WithLp.ofLp (x:E3)) ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) k)
          (chartAt ℂ p p)) ∧
      ∀a:Fin 3→ℂ, ∃u:ℕ→M,∃b:ℂ,∃v:Fin 3→ℂ, ‖v‖=1 ∧ (∑k,a k*v k)=0 ∧
        Tendsto (fun n=>‖(u n).val‖) atTop atTop ∧ Tendsto (fun n=>∑k,a k*Z (u n) k) atTop (𝓝 b) ∧
        Tendsto (fun n=>‖Z (u n)‖⁻¹ • Z (u n)) atTop (𝓝 v) := by
  let _:=S
  let _:=hS.1
  obtain ⟨K,ck,W,real,forms⟩:=actual_end_primitives_for_prescribed_induced_structure hM normal hS
  have cm:IsClosed M:=by
    obtain ⟨s,hs⟩:=hM
    rw [←hs]
    exact (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isClosed_range
  refine ⟨K,ck,fun p k=>W k p,fun p k=>real k p,forms,?_⟩
  intro a
  apply physical_projection_has_kernel_limit cm _ (fun p k=>real k p) a
  intro esc
  exact no (actual_escaping_scalar_gives_conformal_fill_and_pole hM hS _
    (actual_end_projection_is_holomorphic ck W (fun k p hp=>(forms k p hp).1) a) esc).1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_no_conformal_fill_meets_every_complex_hyperplane

