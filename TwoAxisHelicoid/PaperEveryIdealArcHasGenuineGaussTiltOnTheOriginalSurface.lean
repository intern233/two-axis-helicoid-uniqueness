import TwoAxisHelicoid.PaperAnnularCoefficientCannotCollapseRelativeToATransverseCoefficient
import TwoAxisHelicoid.PaperUniformNullCoefficientRatiosNearAnUnorientedCoordinateNormal
import TwoAxisHelicoid.PaperActualNormalAnnihilatesAnalyticNullCoordinateVector
import TwoAxisHelicoid.PaperPhysicalSpatialLimit
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- On every open arc of a genuine finite-modulus end of an original
embedded minimal punctured torus, one finds points arbitrarily far down
the collar at which the true normal stays a fixed positive distance from
both orientations of any prescribed coordinate axis. -/
theorem every_actual_finite_modulus_ideal_arc_has_nonvanishing_unoriented_Gauss_tilt
    {M:Set E3} (surface:IsEmbeddedMinimalPuncturedTorus M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (induced:IsComplexStructureOf M N S) :
    letI:=S
    ∀ d:OpenPartialHomeomorph M ℂ,d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    IsCompact d.sourceᶜ → ∀r R:ℝ,0<r → r<R → d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R} →
    ∀ k:Fin 3,let m:E3:=EuclideanSpace.single k 1
      ∀u:ℂ,‖u‖=r → ∀V∈𝓝 u, ∃η>0,∀t:ℝ,r<t →
        ∃z∈V,z∈d.target ∧ ‖z‖<t ∧ η≤‖N (d.symm z:E3)-m‖ ∧ η≤‖N (d.symm z:E3)+m‖ := by
  let _:=S
  let _:=induced.1
  intro d hd core r R rp rR target k m u hu V vN
  by_contra! flat
  obtain ⟨j,diff⟩:=exists_ne k
  let Y:ℂ→Fin 3→ℝ:=(fun x:M=>WithLp.ofLp (x:E3)) ∘ d.symm
  let C:=immersionComplexCoefficient Y
  let Ω: Set ℂ:={z:ℂ|r<‖z‖ ∧ ‖z‖<R}
  have geom(z:ℂ)(hz:z∈Ω):=(actual_maximal_chart_has_analytic_orthogonal_null_coordinates surface normal induced d hd z (target.symm ▸ hz))
  have all(k':Fin 3): AnalyticOnNhd ℂ (fun w=>C w k') Ω:=fun z hz=>(geom z hz).1 k'
  have collapse:=annular_coefficient_zero_of_uniform_relative_decay_on_an_ideal_neighborhood rp rR (all k) (all j) hu vN (by
    intro ε ep
    obtain ⟨δ,dp,ratio⟩:=null_coordinate_small_relative_to_transverse_near_unsigned_pole diff.symm ep
    obtain ⟨t,rt,cold⟩:=flat δ dp
    refine ⟨min t R,lt_min rt rR,?_⟩
    intro z zv zl zu
    have hz:z∈Ω:=⟨zl,zu.trans_le (min_le_right ..)⟩
    have data:=geom z hz
    have small : ‖N (d.symm z:E3)-m‖<δ ∨ ‖N (d.symm z:E3)+m‖<δ:=by
      by_cases close:‖N (d.symm z:E3)-m‖<δ
      · exact Or.inl close
      · exact Or.inr (cold z zv (target.symm ▸ hz) (zu.trans_le (min_le_left ..)) (le_of_not_gt close))
    have less:=ratio (N (d.symm z:E3)) (C z) small data.2.1 data.2.2.1 data.2.2.2.1
    refine ⟨?_,less⟩
    intro e
    rw [e,norm_zero,mul_zero] at less
    exact (norm_nonneg _).not_gt less)
  let H:=fun z:ℂ=>Y z k
  have op:IsOpen Ω:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have deriv(z:ℂ)(hz:z∈Ω):HasFDerivAt H (0:ℂ→L[ℝ]ℝ) z:=by
    have hv:=(geom z hz).2.2.2.2 k
    change HasFDerivAt H (realCoefficientDerivative (C z k)) z at hv
    rw [show C z k=0 from collapse hz] at hv
    simpa [realCoefficientDerivative] using hv
  obtain ⟨b,constant⟩:=op.exists_is_const_of_fderiv_eq_zero (𝕜:=ℝ) (complex_open_annulus_isPreconnected rp.le)
    (fun z hz=>(deriv z hz).differentiableAt.differentiableWithinAt) (fun z hz=>(deriv z hz).fderiv)
  have constEnd:∀ᶠ y:M in cocompact M,(y:E3) k=b:=by
    have src:d.source∈cocompact M:=by simpa only [compl_compl] using core.compl_mem_cocompact
    filter_upwards [src] with y hy
    have atY:=constant (d y) (by change d y ∈ {z:ℂ|r<‖z‖ ∧ ‖z‖<R};rw [←target];exact d.map_source hy)
    change (d.symm (d y):E3) k = b at atY
    rwa [d.left_inv hy] at atY
  obtain ⟨s,hs⟩:=surface
  have ei:IsClosedEmbedding (coordinateToEuclidean ∘ s.position):=
    surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let J:s.carrier≃ₜM:=ei.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  have jp(p:s.carrier):(J p:E3)=coordinateToEuclidean (s.position p):=rfl
  have level:∀ᶠ p:s.carrier in cocompact s.carrier,inner ℝ m (coordinateToEuclidean (s.position p))=b:=by
    filter_upwards [J.isClosedEmbedding.tendsto_cocompact.eventually constEnd] with p hp
    change inner ℝ (EuclideanSpace.single k 1) (coordinateToEuclidean (s.position p))=b
    change ((J p):E3) k=b at hp
    rw [jp] at hp
    rw [EuclideanSpace.inner_single_left];simpa using hp
  apply s.no_finite_nonzero_projection m (by simp [m]) b
  exact tendsto_const_nhds.congr' (level.mono fun _ he=>he.symm)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_actual_finite_modulus_ideal_arc_has_nonvanishing_unoriented_Gauss_tilt
