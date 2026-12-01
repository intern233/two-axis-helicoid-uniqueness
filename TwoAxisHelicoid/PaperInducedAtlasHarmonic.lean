import TwoAxisHelicoid.PaperInducedChartMetric
import TwoAxisHelicoid.PaperWeakChartTransport

/-! Every atlas satisfying the paper's actual induced-complex-structure
definition has smooth regular harmonic conformal inclusion charts.
Only the original PaperSurface geometry is used; no end or axes premise. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Matrix Set Filter Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace
set_option maxHeartbeats 2000000

theorem paper_induced_atlas_harmonic {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (normal : ContinuousOn N M) (unit : ∀ x∈M,‖N x‖=1) :
    letI:=S
    ∀ d∈atlas ℂ M,
      RegularImmersionChart (fun x : M => WithLp.ofLp (x:E3)) d ∧
      ∀ y∈d.target,HarmonicAt ((fun x : M => WithLp.ofLp (x:E3)) ∘ d.symm) y ∧
        ConformalCoordinateDerivatives ((fun x : M => WithLp.ofLp (x:E3)) ∘ d.symm) y := by
  let _:=S
  obtain ⟨s,hs⟩ := hM
  let C:=PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have emb : IsEmbedding (coordinateToEuclidean ∘ s.position) :=
    C.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let j : s.carrier ≃ₜ M:=emb.toHomeomorph.trans (Homeomorph.setCongr hs)
  let F : M → Fin 3 → ℝ:=fun x => WithLp.ofLp (x:E3)
  let n : M → Fin 3 → ℝ:=fun x => WithLp.ofLp (N x)
  have fj : F ∘ j=s.position := rfl
  have en : IsEmbedding (F ∘ j) := fj.symm ▸ s.closedEmbedding.isEmbedding
  have reg : ∀ x,RegularImmersionChart (F ∘ j) (chartAt ℂ x) := by
    rw [fj]
    exact smooth_surface_regular_manifold_chart s.smooth s.immersion
  have minimal : ∀ x,coordinateMeanCurvature ((F ∘ j) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)=0 := by
    rw [fj]
    exact s.minimal
  have nc : Continuous n := C.continuous.comp (continuousOn_iff_continuous_domRestrict.mp normal)
  have weak : ∀ d∈atlas ℂ M,WeakOrientedIsothermalChart F n d :=
    induced_complex_chart_weak hS unit
  have cover : ∀ x : M,∃ d : OpenPartialHomeomorph M ℂ,
      WeakOrientedIsothermalChart F n d ∧ x∈d.source := fun x =>
    ⟨chartAt ℂ x,weak _ (chart_mem_atlas ℂ x),mem_chart_source ℂ x⟩
  intro d hd
  exact weak_minimal_chart_harmonic_transport j en reg minimal nc cover (weak d hd)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_induced_atlas_harmonic
