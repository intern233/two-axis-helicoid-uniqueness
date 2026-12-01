import TwoAxisHelicoid.MultiplierCanonicalSquare
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-! The global cotangent trivialization dz on the actual compact quotient
complex manifold. The transition maps are differentiated, so the bundle
identification uses the genuine manifold tangent and cotangent bundles. -/

namespace TwoAxisHelicoid
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold

/-- Every actual quotient-chart transition on the compact torus has identity
complex derivative wherever the two charts overlap. -/
theorem period_torus_tangent_core_change (L : PeriodPair) (i j q : PeriodTorus L)
    (hi : q∈(chartAt ℂ i).source) (hj : q∈(chartAt ℂ j).source) :
    (tangentBundleCore 𝓘(ℂ) (PeriodTorus L)).coordChange (achart ℂ i) (achart ℂ j) q =
      ContinuousLinearMap.id ℂ ℂ := by
  let e := chartAt ℂ i
  let f := chartAt ℂ j
  have overlap : e q∈(e.symm.trans f).source := by
    refine ⟨e.map_source hi,?_⟩
    change e.symm (e q)∈f.source
    rwa [e.left_inv hi]
  have d := torus_chart_transition_complex_derivative L e f
    (periodTorus_chart_symm_eq_projection L i)
    (periodTorus_chart_symm_eq_projection L j) overlap
  rw [tangentBundleCore_coordChange_achart]
  simpa only [mfld_simps, fderivWithin_univ] using d.fderiv

/-- The genuine tangent trivialization is the identity on vector coordinates. -/
theorem period_torus_tangent_trivialization (L : PeriodPair) {i q : PeriodTorus L}
    (hq : q∈(chartAt ℂ i).source) :
    (trivializationAt ℂ (TangentSpace 𝓘(ℂ) : PeriodTorus L → Type) i).continuousLinearMapAt ℂ q =
      ContinuousLinearMap.id ℂ ℂ := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hq]
  exact period_torus_tangent_core_change L q i q (mem_chart_source ℂ q) hq

theorem period_torus_tangent_inverse_trivialization (L : PeriodPair) {i q : PeriodTorus L}
    (hq : q∈(chartAt ℂ i).source) :
    (trivializationAt ℂ (TangentSpace 𝓘(ℂ) : PeriodTorus L → Type) i).symmL ℂ q =
      ContinuousLinearMap.id ℂ ℂ := by
  rw [TangentBundle.symmL_trivializationAt_eq_core hq]
  exact period_torus_tangent_core_change L i q q hq (mem_chart_source ℂ q)

/-- The genuine cotangent bundle, with the standard Hom-bundle topology
and manifold atlas. -/
abbrev TorusCotangentTotal (L : PeriodPair) :=
  Bundle.TotalSpace (ℂ →L[ℂ] ℂ)
    (fun q : PeriodTorus L => TangentSpace 𝓘(ℂ) q →L[ℂ] Bundle.Trivial (PeriodTorus L) ℂ q)

/-- Coordinates of an actual complex covector in the dz trivialization. -/
theorem period_torus_covector_coordinates (L : PeriodPair) {i q : PeriodTorus L}
    (hq : q∈(chartAt ℂ i).source) (v : TorusCanonicalFiber L q) :
    ContinuousLinearMap.inCoordinates ℂ (TangentSpace 𝓘(ℂ) : PeriodTorus L → Type)
      ℂ (Bundle.Trivial (PeriodTorus L) ℂ) i q i q v = (show ℂ →L[ℂ] ℂ from v) := by
  unfold ContinuousLinearMap.inCoordinates
  rw [period_torus_tangent_inverse_trivialization L hq]
  change (Bundle.Trivial.trivialization (PeriodTorus L) ℂ).continuousLinearMapAt ℂ q ∘L
    (show ℂ →L[ℂ] ℂ from v) ∘L ContinuousLinearMap.id ℂ ℂ = _
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization]
  apply ContinuousLinearMap.ext
  intro u
  rfl

/-- The global dz trivialization maps coefficient covectors to the actual
cotangent bundle, preserving the fiber over every point. -/
def torusCotangentFromProduct (L : PeriodPair)
    (v : PeriodTorus L × (ℂ →L[ℂ] ℂ)) : TorusCotangentTotal L := ⟨v.1,v.2⟩

theorem torusCotangentFromProduct_analytic (L : PeriodPair) :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
      (torusCotangentFromProduct L) := by
  intro v
  apply (contMDiffAt_hom_bundle (torusCotangentFromProduct L)).mpr
  refine ⟨contMDiffAt_fst,?_⟩
  apply contMDiffAt_snd.congr_of_eventuallyEq
  have h := continuous_fst.continuousAt.eventually
    ((chartAt ℂ v.1).open_source.mem_nhds (mem_chart_source ℂ v.1))
  filter_upwards [h] with w hw
  exact period_torus_covector_coordinates L hw w.2

/-- The inverse global trivialization is analytic as a map out of the
actual cotangent bundle. -/
theorem torusCotangentToProduct_analytic (L : PeriodPair) :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
      (fun v : TorusCotangentTotal L => (v.1,(show ℂ →L[ℂ] ℂ from v.2))) := by
  intro v
  have h : ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ))
      (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω (id : TorusCotangentTotal L → _) v := contMDiffAt_id
  obtain ⟨hb,hf⟩ := (contMDiffAt_hom_bundle (id : TorusCotangentTotal L → _)).mp h
  apply hb.prodMk
  apply hf.congr_of_eventuallyEq
  have near := (FiberBundle.continuous_proj (ℂ →L[ℂ] ℂ)
    (fun q : PeriodTorus L => TangentSpace 𝓘(ℂ) q →L[ℂ] Bundle.Trivial (PeriodTorus L) ℂ q)).continuousAt.eventually
    ((chartAt ℂ v.1).open_source.mem_nhds (mem_chart_source ℂ v.1))
  filter_upwards [near] with w hw
  exact (period_torus_covector_coordinates L hw w.2).symm

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.period_torus_tangent_trivialization
#print axioms TwoAxisHelicoid.period_torus_tangent_inverse_trivialization

#print axioms TwoAxisHelicoid.torusCotangentFromProduct_analytic
#print axioms TwoAxisHelicoid.torusCotangentToProduct_analytic
