import TwoAxisHelicoid.PaperFiniteEnergyConformalPuncture
import TwoAxisHelicoid.PaperRawDirichletParameter
import TwoAxisHelicoid.PaperEndDifferentialGradBound
import TwoAxisHelicoid.PaperSingleTangentGraphInducedArea
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Bundle Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open scoped ContDiff Manifold RealInnerProductSpace TwoAxisHelicoid.PlateauOperators
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
private local instance (U:TopologicalSpace.Opens ℂ):SigmaCompactSpace U:=by
  let _:LocallyCompactSpace U:=U.isOpen.locallyCompactSpace;infer_instance

theorem paper_construction_2_9_part_2_of_finite_intrinsic_dirichlet_energy
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (f:s.carrier→ℝ) (sm:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f) (esc:Tendsto f (cocompact s.carrier) atTop)
    (fin:Integrable (normGradSqFun s.physicalInducedMetric f) s.physicalRiemannianArea):
    letI:=S
    ∃T:ChartedSpace ℂ (OnePoint M),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M):=by
  let _:=S
  let _:=hS.1
  let _:=s.physical_sigmaCompactSpace
  let B:=normGradSqFun s.physicalInducedMetric f
  have emb:IsEmbedding (coordinateToEuclidean ∘ s.position):=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let j:s.carrier≃ₜM:=emb.toHomeomorph.trans (Homeomorph.setCongr hs)
  have jp(q:s.carrier):(j q:E3)=coordinateToEuclidean (s.position q):=rfl
  have tj:Tendsto j.symm (cocompact M) (cocompact s.carrier):=by
    intro V hv
    obtain ⟨K,ck,sub⟩:=mem_cocompact.mp hv
    change j.symm ⁻¹' V∈cocompact M
    filter_upwards [(ck.image j.continuous).compl_mem_cocompact] with y hy
    exact sub (fun hyk=>hy ⟨j.symm y,hyk,j.apply_symm_apply y⟩)
  apply raw_induced_compactification_of_finite_dirichlet_exhaustion ⟨s,hs⟩ hS (f ∘ j.symm) (esc.comp tj)
  intro d hd _
  let U:TopologicalSpace.Opens ℂ:=⟨d.target,d.open_target⟩
  let X:ℂ→E3:=fun z=>d.symm z
  obtain ⟨Φ,eq,src,sx,ij,conf,gm⟩:=raw_dirichlet_parameter s hs j jp normal hS d hd
  have sub:(U:Set ℂ)⊆Φ.source:=src ▸ subset_rfl
  let F:ℂ→ℝ:=f ∘ Φ
  have feq:(f ∘ j.symm) ∘ d.symm=F:=by dsimp only [F];rw [eq];rfl
  have dp(z:ℂ)(hz:z∈U):MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z:=Φ.mdifferentiableAt (by simp) (sub hz)
  have df(z:ℂ)(hz:z∈U):DifferentiableAt ℝ F z:=mdifferentiableAt_iff_differentiableAt.mp ((sm.mdifferentiableAt (by simp)).comp z (dp z hz))
  have bi:=physical_integrable_on_partial_chart s.physicalInducedMetric Φ U sub B fin
  rw [gm sub] at bi
  have area:=euclidean_end_chart_weighted_area U sx ij conf (B ∘ Φ) bi
  have repr:(coordinateToEuclidean ∘ s.position) ∘ Φ=X:=by
    funext z
    change coordinateToEuclidean (s.position (Φ z))=_
    rw [←jp,eq];exact congrArg Subtype.val (j.apply_symm_apply _)
  have energy(z:ℂ)(hz:z∈U):‖fderiv ℝ F z‖^2≤‖fderiv ℝ X z 1‖^2*B (Φ z):=by
    apply end_norm_derivative_of_metric s.carrier s.physicalInducedMetric Φ f (dp z hz)
      (sm.mdifferentiableAt (by simp)) (sq_nonneg _)
    intro v
    have eg:=s.physical_induced_metric_on_any_parameter Φ z (dp z hz) v v
    rw [repr] at eg
    exact eg.trans ((conformal_linear_inner (fderiv ℝ X z) (conf z hz).1 (conf z hz).2 v v).trans (by rw [real_inner_self_eq_norm_sq]))
  refine ⟨∅,isCompact_empty,fun z hz _=>feq ▸ df z hz,?_⟩
  rw [feq]
  have energyInt:IntegrableOn (fun z=>‖fderiv ℝ F z‖^2) (U:Set ℂ):=by
    apply area.mono' (((measurable_fderiv ℝ F).norm.pow_const (2:ℕ)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ:=volume) U.isOpen.measurableSet] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact energy z hz
  exact energyInt.mono_set fun z hz=>hz.1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_construction_2_9_part_2_of_finite_intrinsic_dirichlet_energy
