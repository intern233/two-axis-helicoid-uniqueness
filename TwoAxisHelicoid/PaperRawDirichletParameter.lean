import TwoAxisHelicoid.PaperGeometricInducedAtlas
import TwoAxisHelicoid.PaperRawEuclideanInducedMetric
import TwoAxisHelicoid.PaperInducedAtlasHarmonic
import TwoAxisHelicoid.MaximalHarmonicImmersionChart
import TwoAxisHelicoid.PaperPullbackEndIntegrability
import TwoAxisHelicoid.PaperConformalEndAreaDensity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Bundle Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold RealInnerProductSpace
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem raw_dirichlet_parameter {M:Set E3} (s:PaperSurface) (hs:s.image=M) (j:s.carrier≃ₜM)
    (jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3} (normal:IsGeometricUnitNormalField M N) {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ) (hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M):
    let U:TopologicalSpace.Opens ℂ:=⟨d.target,d.open_target⟩
    let X:ℂ→E3:=fun z=>d.symm z
    ∃Φ:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ s.carrier ∞,
      (Φ:ℂ→s.carrier)=j.symm ∘ d.symm ∧ Φ.source=U ∧
      ∃sm:ContDiffOn ℝ ∞ X U,∃ij:∀z∈U,Injective (fderiv ℝ X z),
      (∀z∈U,inner ℝ (fderiv ℝ X z 1) (fderiv ℝ X z I)=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖) ∧
      ∀sub:(U:Set ℂ)⊆Φ.source,partialChartMetric s.physicalInducedMetric Φ sub=euclideanChartMetric U X sm ij:=by
  let _:=S
  let _:=hS.1
  intro U X
  let F(q:M):Fin 3→ℝ:=WithLp.ofLp (q:E3)
  let W:=F ∘ d.symm
  have hX:coordinateToEuclidean ∘ W=X:=rfl
  have ch:∀d∈atlas ℂ M,HarmonicImmersionChart F d:=by
    intro e he z hz
    obtain ⟨reg,harm⟩:=paper_induced_atlas_harmonic ⟨s,hs⟩ hS normal.continuous normal.unit e he
    exact ⟨fun b=>(harm z hz).1.comp_CLM (ContinuousLinearMap.proj b),(harm z hz).2,(reg z hz).2⟩
  have dom:=harmonic_immersion_chart_maximal ch hd
  have sw(z:ℂ)(hz:z∈U):ContDiffAt ℝ ∞ W z:=contDiffAt_pi.mpr (fun b=>(_root_.HarmonicAt.analyticAt ((dom z hz).1 b)).contDiffAt)
  have we(z:ℂ)(hz:z∈U):fderiv ℝ X z=coordinateToEuclidean.comp (fderiv ℝ W z):=
    (coordinateToEuclidean.hasFDerivAt.comp z ((sw _ hz).differentiableAt (by simp)).hasFDerivAt).fderiv
  have sm:ContDiffOn ℝ ∞ X U:=fun z hz=>(coordinateToEuclidean.contDiff.contDiffAt.comp z (sw z hz)).contDiffWithinAt
  have ij(z:ℂ)(hz:z∈U):Injective (fderiv ℝ X z):=by rw [we z hz];exact surfaceCartesianEquiv.symm.injective.comp (dom z hz).2.2
  let φ:=j.symm ∘ d.symm
  have act:s.position ∘ φ=W:=by
    funext z
    have h:=jp (j.symm (d.symm z))
    rw [j.apply_symm_apply] at h
    exact congrArg WithLp.ofLp h.symm
  obtain ⟨Φ,e,src⟩:=embedded_surface_parameter_partial_chart s.closedEmbedding.isEmbedding s.regular_charts U
    (fun z hz=>act ▸ sw z hz) (fun z hz=>act ▸ (dom z hz).2.2)
    (j.symm.injective.injOn.comp d.symm.injOn (fun _ _=>mem_univ _))
  refine ⟨Φ,e,src,sm,ij,?_,?_⟩
  · intro z hz
    obtain ⟨equal,orth⟩:=(conformalCoordinateDerivatives_iff_dot ((sw _ hz).differentiableAt (by simp))).mp (dom z hz).2.1
    rw [we z hz];change ⟪coordinateToEuclidean (fderiv ℝ W z 1),coordinateToEuclidean (fderiv ℝ W z I)⟫=0 ∧
      ‖coordinateToEuclidean (fderiv ℝ W z 1)‖=‖coordinateToEuclidean (fderiv ℝ W z I)‖
    refine ⟨by rw [inner_eq_dot];exact orth,?_⟩
    have eq:‖coordinateToEuclidean (fderiv ℝ W z 1)‖^2=‖coordinateToEuclidean (fderiv ℝ W z I)‖^2:=by
      rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,inner_eq_dot,inner_eq_dot];exact equal
    nlinarith [norm_nonneg (coordinateToEuclidean (fderiv ℝ W z 1)),norm_nonneg (coordinateToEuclidean (fderiv ℝ W z I))]
  · intro sub
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    have eq:(coordinateToEuclidean ∘ s.position) ∘ Φ=X:=by rw [e];exact congrArg (coordinateToEuclidean ∘ ·) act
    have g:=s.physical_induced_metric_on_any_parameter Φ x
      (((Φ.contMDiffOn_toFun x (sub x.property)).contMDiffAt (Φ.open_source.mem_nhds (sub x.property))).mdifferentiableAt (by simp)) v w
    rw [eq] at g
    exact (partialChartMetric_inner s.physicalInducedMetric Φ sub x v w).trans (g.trans (euclideanChartMetric_inner U X sm ij x v w).symm)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_dirichlet_parameter
