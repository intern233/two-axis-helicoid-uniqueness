import TwoAxisHelicoid.FiniteIsolatedCriticalLocus
import TwoAxisHelicoid.MaximalHarmonicImmersionChart
import TwoAxisHelicoid.OriginalPoleEndTorusReduction
import Mathlib.Analysis.Analytic.IsolatedZeros

namespace TwoAxisHelicoid
open Set Filter Topology Complex
open scoped Topology Manifold ContDiff

/-- Vanishing of the measured height differential is independent of the
maximal holomorphic chart used to measure it on the physical surface. -/
theorem physical_height_zero_chart_iff {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ,ℂ) ω M] {X : M → Fin 3 → ℝ}
    (charts : ∀ e∈atlas ℂ M, HarmonicImmersionChart X e) (x : M)
    {e d : OpenPartialHomeomorph M ℂ}
    (he : e∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M) (hd : d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (xe : x∈e.source) (xd : x∈d.source) :
    immersionComplexCoefficient (X ∘ e.symm) (e x) 2=0 ↔ immersionComplexCoefficient (X ∘ d.symm) (d x) 2=0 := by
  let u := e.symm.trans d
  have back : e.symm (e x)∈d.source := by rw [e.left_inv xe]; exact xd
  have overlap : e x∈u.source := ⟨e.map_source xe,back⟩
  have val : u (e x)=d x := congrArg d (e.left_inv xe)
  have ha := (complexAtlas_realized_transition he hd overlap).analyticAt
  have dn := holomorphic_transition_deriv_ne_zero he hd overlap
  have diff : DifferentiableAt ℝ (X ∘ d.symm) (u (e x)) :=
    (analyticAt_pi_iff.mpr (fun j => _root_.HarmonicAt.analyticAt
      ((harmonic_immersion_chart_maximal charts hd _ (d.map_source overlap.2)).1 j))).differentiableAt
  have germ : (fun z => X (e.symm z) 2) =ᶠ[𝓝 (e x)] fun z => X (d.symm (u z)) 2 := by
    filter_upwards [u.open_source.mem_nhds overlap] with z hz
    exact congrArg (fun q => X q 2) (d.left_inv hz.2).symm
  have coeff : immersionComplexCoefficient (X ∘ e.symm) (e x) 2=
      immersionComplexCoefficient ((X ∘ d.symm) ∘ u) (e x) 2 :=
    congrArg (fun L : ℂ →L[ℝ] ℝ => (L 1 : ℂ)-I*(L I : ℂ)) (germ.fderiv_eq (𝕜:=ℝ))
  rw [coeff,immersionComplexCoefficient_comp_holomorphic diff ha.differentiableAt.hasDerivAt,val]
  exact mul_eq_zero_iff_left dn

/-- A genuine end pole excludes all height critical points outside a compact
core. Analytic isolation and connectedness give finiteness, with no assumption
on the genus, number, multiplicity, or placement of the critical points. -/
theorem physical_height_critical_locus_finite {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M] [NoncompactSpace M] [PreconnectedSpace M]
    {X : M → Fin 3 → ℝ} (charts : ∀ e∈atlas ℂ M, HarmonicImmersionChart X e) (A : GeometricDoublePoleEnd X) :
    {p : M | immersionComplexCoefficient (X ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) 2=0}.Finite := by
  let P := {p : M | immersionComplexCoefficient (X ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) 2=0}
  have equiv (e : OpenPartialHomeomorph M ℂ) (he : e∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
      (x : M) (hx : x∈e.source) : x∈P ↔ immersionComplexCoefficient (X ∘ e.symm) (e x) 2=0 :=
    physical_height_zero_chart_iff charts x (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ,ℂ)) x) he
      (mem_chart_source ℂ x) hx
  apply finite_of_isolated_or_interior P
  · intro x
    let e := chartAt ℂ x
    let f := fun z => immersionComplexCoefficient (X ∘ e.symm) z 2
    have he : e∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M := IsManifold.chart_mem_maximalAtlas x
    have hx : x∈e.source := mem_chart_source ℂ x
    have an : AnalyticAt ℂ f (e x) :=
      scalarComplexCoefficient_analyticAt ((charts e (chart_mem_atlas ℂ x) _ (e.map_source hx)).1 2)
    rcases an.eventually_eq_zero_or_eventually_ne_zero with zero|isolated
    · left
      filter_upwards [e.open_source.mem_nhds hx,(e.continuousAt hx).eventually zero] with y hy vanishes
      exact (equiv e he y hy).mpr vanishes
    · right
      have around := (e.continuousAt hx).eventually (eventually_nhdsWithin_iff.mp isolated)
      filter_upwards [e.open_source.mem_nhds hx,around] with y hy iso
      intro crit
      by_contra ne
      have different : e y≠e x := fun eq => ne (e.injOn hy hx eq)
      exact iso different ((equiv e he y hy).mp crit)
  · let E := A.endChart
    have src : E.coord.source∈cocompact M := by simpa only [compl_compl] using E.compact_core.compl_mem_cocompact
    have nz : ∀ᶠ x in cocompact M, E.coord x≠0 := by
      filter_upwards [src] with x hx
      exact E.coord_ne_zero hx
    have near : Tendsto E.coord (cocompact M) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨E.to_zero,nz⟩
    have ord : meromorphicOrderAt (fun z => immersionComplexCoefficient (X ∘ E.coord.symm) z 2) 0≠⊤ := by
      rw [A.heightOrder]; decide
    have eventuallyNonzero := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero A.height).mp ord
    filter_upwards [src,near.eventually eventuallyNonzero] with x hx nonzero
    exact fun crit => nonzero ((equiv E.coord A.holomorphic x hx).mp crit)

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.physical_height_zero_chart_iff
#print axioms TwoAxisHelicoid.physical_height_critical_locus_finite
