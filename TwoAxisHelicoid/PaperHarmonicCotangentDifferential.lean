import TwoAxisHelicoid.PaperBiholomorphicPartialDifferential
import TwoAxisHelicoid.HarmonicComplexCoefficient
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-! The actual (1,0)-differential of a harmonic map from any genuine
Riemann surface is a holomorphic section of its actual cotangent bundle.
All comparisons use the original charts and the real manifold derivative. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle InnerProductSpace
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2400000
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω Y]
variable (X : Y → Fin 3 → ℝ)
  (harmonic : ∀ q : Y,∀ z∈(chartAt ℂ q).target,∀ j : Fin 3,
    HarmonicAt (fun w=>X ((chartAt ℂ q).symm w) j) z)

omit [IsManifold 𝓘(ℂ) ω Y] in
include harmonic in
theorem harmonicSurfaceMap_mdifferentiable (q : Y) :
    MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) X q := by
  let c:=chartAt ℂ q
  have hq : q∈c.source:=mem_chart_source ℂ q
  have hd : DifferentiableAt ℝ (X ∘ c.symm) (c q):=
    (analyticAt_pi_iff.mpr fun j=>(_root_.HarmonicAt.analyticAt (harmonic q (c q) (c.map_source hq) j))).differentiableAt
  have hc : ContinuousAt X q := by
    have h:=hd.continuousAt.comp (c.continuousAt hq)
    apply h.congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds hq] with y hy
    exact (congrArg X (c.left_inv hy)).symm
  apply (mdifferentiableAt_iff _ _).mpr
  refine ⟨hc,?_⟩
  simpa only [mfld_simps] using hd.differentiableWithinAt (s:=Set.univ)

include harmonic in
theorem harmonicSurfacePartialX_chart_coefficient (q y : Y)
    (hy : y∈(chartAt ℂ q).source) (j : Fin 3) :
    (surfacePartialX X y j) ((trivializationAt ℂ (TangentSpace 𝓘(ℂ)) q).symmL ℂ y (1:ℂ))=
      immersionComplexCoefficient (X ∘ (chartAt ℂ q).symm) (chartAt ℂ q y) j/2 := by
  let c:=chartAt ℂ q
  have ht : c y∈c.target:=c.map_source hy
  have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c.symm (c y) := by
    exact ((contMDiffOn_chart_symm (I:=𝓘(ℂ)) (n:=ω) (x:=q)) (c y) ht).contMDiffAt
      (c.open_target.mem_nhds ht) |>.mdifferentiableAt (by simp)
  have hx := harmonicSurfaceMap_mdifferentiable X harmonic (c.symm (c y))
  have pull:=surfacePartialX_holomorphic_pullback c.symm X (c y) hd hx j
  have D : (trivializationAt ℂ (TangentSpace 𝓘(ℂ)) q).symmL ℂ y=
      (show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) c.symm (c y)) := by
    rw [TangentBundle.symmL_trivializationAt hy]
    simp only [mfld_simps,mfderivWithin_univ]
    rfl
  rw [D]
  have pe:=congrArg (fun f : ℂ →L[ℂ] ℂ=>f 1) pull
  change surfacePartialX (X ∘ c.symm) (c y) j (1:ℂ)=
    surfacePartialX X (c.symm (c y)) j (mfderiv 𝓘(ℂ) 𝓘(ℂ) c.symm (c y) (1:ℂ)) at pe
  rw [c.left_inv hy] at pe
  erw [← pe,surfacePartialX_plane]
  have hdx : DifferentiableAt ℝ (X ∘ c.symm) (c y):=
    (analyticAt_pi_iff.mpr fun k=>(_root_.HarmonicAt.analyticAt (harmonic q (c y) ht k))).differentiableAt
  simpa only [mul_one] using paperPartialX_of_nullDerivative (immersionComplexCoefficient_hasFDerivAt hdx) (1:ℂ) j

include harmonic in
theorem harmonicSurfacePartialX_holomorphic (j : Fin 3) :
    ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
      (fun q=> (⟨q,surfacePartialX X q j⟩ : SurfaceCotangentTotal (Y:=Y))) := by
  intro q
  let c:=chartAt ℂ q
  have hq : q∈c.source:=mem_chart_source ℂ q
  have hp : AnalyticAt ℂ (fun z=>immersionComplexCoefficient (X ∘ c.symm) z j/2) (c q) :=
    (scalarComplexCoefficient_analyticAt (harmonic q (c q) (c.map_source hq) j)).div_const
  have hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω c q:=
    (contMDiffOn_chart (I:=𝓘(ℂ)) (n:=ω) (x:=q) q hq).contMDiffAt (c.open_source.mem_nhds hq)
  have hs:=hp.contDiffAt.contMDiffAt.comp q hc
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id,?_⟩
  have hh:=complexCovectorCoefficientEquiv.symm.contDiff.contMDiff.contMDiffAt.comp q hs
  apply hh.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hq] with y hy
  apply complexCovectorCoefficientEquiv.injective
  simp only [Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply]
  change (ContinuousLinearMap.inCoordinates ℂ (TangentSpace (M:=Y) 𝓘(ℂ))
    ℂ (Bundle.Trivial Y ℂ) q y q y (surfacePartialX X y j)) (1:ℂ)=_
  simp only [ContinuousLinearMap.inCoordinates,ContinuousLinearMap.comp_apply]
  change (Bundle.Trivial.trivialization Y ℂ).continuousLinearMapAt ℂ y
    ((surfacePartialX X y j) ((trivializationAt ℂ (TangentSpace 𝓘(ℂ)) q).symmL ℂ y (1:ℂ)))=_
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization]
  change (surfacePartialX X y j) ((trivializationAt ℂ (TangentSpace 𝓘(ℂ)) q).symmL ℂ y (1:ℂ))=_
  exact harmonicSurfacePartialX_chart_coefficient X harmonic q y hy j

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.harmonicSurfaceMap_mdifferentiable
#print axioms TwoAxisHelicoid.Paper.harmonicSurfacePartialX_chart_coefficient
#print axioms TwoAxisHelicoid.Paper.harmonicSurfacePartialX_holomorphic
