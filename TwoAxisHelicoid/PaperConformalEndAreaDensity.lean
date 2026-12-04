import TwoAxisHelicoid.ConformalChartIntrinsicStability
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Bundle Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold ENNReal RealInnerProductSpace
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
private local instance (U:TopologicalSpace.Opens ℂ):MeasurableSpace U:=borel U
private local instance (U:TopologicalSpace.Opens ℂ):BorelSpace U:=⟨rfl⟩
private local instance (U:TopologicalSpace.Opens ℂ):SigmaCompactSpace U:=by
  let _:LocallyCompactSpace U:=U.isOpen.locallyCompactSpace
  infer_instance

theorem euclidean_end_chart_weighted_area (U:TopologicalSpace.Opens ℂ) {X:ℂ→EuclideanSpace ℝ (Fin 3)}
    (sm:ContDiffOn ℝ ∞ X U) (ij:∀z∈U,Injective (fderiv ℝ X z))
    (con:∀z∈U,⟪fderiv ℝ X z 1,fderiv ℝ X z I⟫=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖)
    (B:ℂ→ℝ) (fin:Integrable (fun p:U=>B p) (riemannianVolumeMeasure 𝓘(ℝ,ℂ) U (euclideanChartMetric U X sm ij))):
    IntegrableOn (fun z=>‖fderiv ℝ X z 1‖^2*B z) (U:Set ℂ):=by
  let R(z:ℂ):=riemannianAreaDensity (euclideanMetric (E:=EuclideanSpace ℝ (Fin 3))) X z
  have rc:Continuous (fun x:U=>R x):=(continuousOn_riemannianAreaDensity _ U.isOpen
    (sm.contMDiffOn.of_le (by simp))).comp_continuous continuous_subtype_val (fun x=>x.property)
  have rm:Measurable (fun x:U=>ENNReal.ofReal (R x)):=ENNReal.measurable_ofReal.comp rc.measurable
  have density:=riemannianVolumeMeasure_induced_complex_open U euclideanMetric X
    (euclidean_chart_restriction_smooth U X sm) (euclidean_chart_restriction_regular U X ij)
  change Integrable _ (riemannianVolumeMeasure _ _ ((euclideanMetric (E:=EuclideanSpace ℝ (Fin 3))).pullback _ _ _)) at fin
  rw [density] at fin
  have weight:Integrable (fun x:U=>(ENNReal.ofReal (R x)).toReal • B x)
      (Measure.comap (Subtype.val:U→ℂ) volume):=
    (integrable_withDensity_iff_integrable_smul' rm (.of_forall fun _=>ENNReal.ofReal_lt_top)).mp fin
  have emb:MeasurableEmbedding (Subtype.val:U→ℂ):=U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα:=borel U)
  have pull:Integrable ((fun z=>‖fderiv ℝ X z 1‖^2*B z) ∘ (Subtype.val:U→ℂ)) (Measure.comap (Subtype.val:U→ℂ) volume):=by
    apply weight.congr
    filter_upwards with x
    change (ENNReal.ofReal (R x)).toReal*B x=_
    change (ENNReal.ofReal (riemannianAreaDensity _ X x)).toReal*B x=_
    rw [conformal_area_density (con x x.property),ENNReal.toReal_ofReal (sq_nonneg _)]
    rfl
  have integral:=emb.integrable_map_iff.mpr pull
  rwa [emb.map_comap,Subtype.range_val] at integral
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.euclidean_end_chart_weighted_area
