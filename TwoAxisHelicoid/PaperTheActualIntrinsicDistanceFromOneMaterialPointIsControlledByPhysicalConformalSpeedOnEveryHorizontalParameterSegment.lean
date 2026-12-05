import TwoAxisHelicoid.PaperRawDirichletParameter
import TwoAxisHelicoid.PaperAllFarIntrinsicBallsOfUpToTheDistanceFromTheGenusCoreLieInsideSingleTrueMaterialPlanarPatches
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.CurveSpeedCalculus
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Topology Metric MeasureTheory Manifold Bundle
open scoped Topology ContDiff Manifold ENNReal Interval RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A horizontal segment in a real surface parameter has its physical path length.
The intrinsic distance to a fixed point can vary by at most this length, including
when the segment crosses the intrinsic cut locus. -/
theorem actual_physical_conformal_speed_on_a_parameter_segment_controls_the_change_of_original_intrinsic_radius
    (s : PaperSurface) (o : s.carrier)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ s.carrier ∞)
    {X : ℂ → E3} (phys : (coordinateToEuclidean ∘ s.position) ∘ Φ = X)
    {u v y : ℝ} (uv : u ≤ v) (inside : ∀ t ∈ Icc u v, (⟨t,y⟩:ℂ) ∈ Φ.source)
    (cd : ContinuousOn (fun t : ℝ => ‖fderiv ℝ X (⟨t,y⟩:ℂ) 1‖) (Icc u v)) :
    (riemannianEDistOf s.physicalInducedMetric o (Φ (⟨u,y⟩:ℂ))).toReal -
      (riemannianEDistOf s.physicalInducedMetric o (Φ (⟨v,y⟩:ℂ))).toReal ≤
      ∫ t in u..v, ‖fderiv ℝ X (⟨t,y⟩:ℂ) 1‖ := by
  let g := s.physicalInducedMetric
  let _ := punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier := s.topologicalType.symm.pathConnectedSpace
  let _ := intrinsicSurfaceMetric g
  let _ : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ):s.carrier→Type _) := ⟨g.toRiemannianMetric⟩
  let j (t:ℝ) : ℂ := ⟨t,y⟩
  have dj (t:ℝ) : HasDerivAt j 1 t := by
    have eq : j = fun w:ℝ => (w:ℂ)+(y:ℂ)*I := by
      funext w
      exact (Complex.re_add_im ⟨w,y⟩).symm
    rw [eq]
    exact (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=t)).add_const _
  have sm (t:ℝ) : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 j t := by
    have eq : j = fun w:ℝ => (w:ℂ)+(y:ℂ)*I := by
      funext w
      exact (Complex.re_add_im ⟨w,y⟩).symm
    rw [eq]
    exact (Complex.ofRealCLM.contDiff.add contDiff_const).contMDiff.contMDiffAt
  have sp (t:ℝ) (ht:t∈Icc u v) := Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds (inside t ht))
  have comp : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 (Φ ∘ j) (Icc u v) :=
    fun t ht => (((sp t ht).of_le (by simp)).comp t (sm t)).contMDiffWithinAt
  have distBound : riemannianEDistOf g (Φ (j u)) (Φ (j v)) ≤ riemannianCurveELength g (Φ ∘ j) u v := by
    rw [riemannianCurveELength_eq_pathELength]
    exact Manifold.riemannianEDist_le_pathELength comp rfl rfl uv
  have speeds (t:ℝ) (ht:t∈Icc u v) : riemannianCurveSpeed g (Φ ∘ j) t = ‖fderiv ℝ X (j t) 1‖ := by
    have md := (sp t ht).mdifferentiableAt (by simp)
    have speed := riemannianCurveSpeed_comp g (r:=(Φ:ℂ→s.carrier)) (v:=j) (t:=t) md (dj t).differentiableAt
    have law := s.physical_induced_metric_on_any_parameter Φ (j t) md (deriv j t) (deriv j t)
    have eq := speed.trans (congrArg Real.sqrt law)
    rw [phys,(dj t).deriv,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)] at eq
    exact eq
  let V (t:ℝ) := ‖fderiv ℝ X (j t) 1‖
  have ii : IntegrableOn V (Ioc u v) := (intervalIntegrable_iff_integrableOn_Ioc_of_le uv).mp (cd.intervalIntegrable_of_Icc uv)
  have length : riemannianCurveELength g (Φ ∘ j) u v = ENNReal.ofReal (∫ t in u..v,V t) := by
    rw [intervalIntegral.integral_of_le uv,ofReal_integral_eq_lintegral_ofReal ii (.of_forall fun _=>norm_nonneg _),restrict_Ioc_eq_restrict_Icc]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact congrArg ENNReal.ofReal (speeds t ht)
  have nonneg : 0 ≤ ∫ t in u..v, V t := intervalIntegral.integral_nonneg uv fun _ _=>norm_nonneg _
  have narrow : dist (Φ (j u)) (Φ (j v)) ≤ ∫ t in u..v,V t := by
    apply (ENNReal.ofReal_le_ofReal_iff nonneg).mp
    rw [←edist_dist,intrinsicSurfaceMetric_edist]
    exact distBound.trans_eq length
  have val (p:s.carrier) : (riemannianEDistOf g o p).toReal = dist o p := by
    rw [←intrinsicSurfaceMetric_edist,edist_dist,ENNReal.toReal_ofReal dist_nonneg]
  change (riemannianEDistOf g o (Φ (j u))).toReal - (riemannianEDistOf g o (Φ (j v))).toReal ≤ ∫ t in u..v,V t
  rw [val,val]
  have tri := dist_triangle o (Φ (j v)) (Φ (j u))
  rw [dist_comm (Φ (j v)) (Φ (j u))] at tri
  linarith only [tri,narrow]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_physical_conformal_speed_on_a_parameter_segment_controls_the_change_of_original_intrinsic_radius
