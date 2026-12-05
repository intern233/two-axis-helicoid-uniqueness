import TwoAxisHelicoid.PaperEveryActualOriginalPuncturedTorusAdmitsAnEndConjugateWhoseExactVerticalFluxAcrossAnyRegularMaterialConnectorIsBoundedByAnyPrimitiveOfItsTiltWeightedHorizontalSpeed
import TwoAxisHelicoid.PaperTheSignedTransverseCompanionDerivativeOnAGenuineContinuousRadialMaterialLift
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace Complex Matrix
open scoped Topology RealInnerProductSpace ContDiff Matrix Manifold
/-- Chart regularity of the actual original position and the material conjugacy differential give ordinary continuity of the conjugate at every exterior point. -/
theorem the_real_material_differential_law_for_the_true_end_conjugate_implies_its_continuity_at_every_exterior_point
    (s:PaperSurface){K:Set s.carrier}{Y:s.carrier→Fin 3→ℝ}
    (reg:∀(q:ℂ→s.carrier)(w:ℂ),q w∉K→DifferentiableAt ℝ (s.position ∘ q) w→DifferentiableAt ℝ (Y ∘ q) w){v:s.carrier}(off:v∉K):
    ContinuousAt Y v:=by
  let e:=chartAt ℂ v
  have ve:v∈e.source:=mem_chart_source ℂ v
  have ez:e.symm (e v)=v:=e.left_inv ve
  have diff:=reg e.symm (e v) (by rw [ez]; exact off) (((s.regular_charts v _ (e.map_source ve)).1.differentiableAt (by simp)))
  have cc:ContinuousAt ((Y ∘ e.symm) ∘ e) v:=diff.continuousAt.comp (e.continuousAt ve)
  apply cc.congr
  filter_upwards [e.open_source.mem_nhds ve] with u hu
  exact congrArg Y (e.left_inv hu)

/-- A continuous true material graph over a straight horizontal segment has vertical conjugate displacement at most its horizontal length times its largest normal tilt. The endpoints may be critical, and the heights and the actual surface slopes may be arbitrarily large. -/
theorem every_continuous_true_material_graph_over_a_straight_horizontal_segment_costs_at_most_its_projected_span_times_normal_tilt_in_vertical_conjugate_even_with_critical_endpoints
    (s:PaperSurface){K:Set s.carrier}{Y:s.carrier→Fin 3→ℝ}{N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (law:∀(q:ℂ→s.carrier)(w:ℂ),q w∉K→DifferentiableAt ℝ (s.position ∘ q) w→
      DifferentiableAt ℝ (Y ∘ q) w ∧ ∀v:ℂ,fderiv ℝ (Y ∘ q) w v= -(surfaceCartesianEquiv (N (coordinateToEuclidean (s.position (q w)))) ⨯₃ fderiv ℝ (s.position ∘ q) w v))
    {a:ℝ}(ha:0<a){n:E3}(un:‖n‖=1)(p:ℝ→s.carrier)(b d:E3){l r C:ℝ}(lr:l≤r)
    (cp:ContinuousOn p (Icc l r))(off:∀t∈Icc l r,p t∉K)
    (pr:∀t∈Icc l r,concentrationPlaneProjection un (a • coordinateToEuclidean (s.position (p t)))=concentrationPlaneProjection un (b+t • d))
    (trans:∀t∈Ioo l r,inner ℝ n (N (coordinateToEuclidean (s.position (p t))))≠0)
    (tilt:∀t∈Ioo l r,‖concentrationPlaneProjection un (N (coordinateToEuclidean (s.position (p t))))‖≤C):
    |inner ℝ n (a • coordinateToEuclidean (Y (p r)))-inner ℝ n (a • coordinateToEuclidean (Y (p l)))|≤C*‖concentrationPlaneProjection un d‖*(r-l):=by
  let P:=concentrationPlaneProjection un
  let X:=fun t:ℝ=>a • coordinateToEuclidean (s.position (p t))
  let F:=fun t:ℝ=>inner ℝ n (a • coordinateToEuclidean (Y (p t)))
  change |F r-F l|≤C*‖P d‖*(r-l)
  rcases lr.lt_or_eq with strict|rfl
  · have cF:ContinuousOn F (Icc l r):=by
      intro t ht
      have cy:=the_real_material_differential_law_for_the_true_end_conjugate_implies_its_continuity_at_every_exterior_point s (fun q w hk dx=>(law q w hk dx).1) (off t ht)
      exact (innerSL ℝ n).continuous.continuousAt.comp_continuousWithinAt (((continuousAt_const (y:=a)).smul (coordinateToEuclidean.continuous.continuousAt.comp cy)).comp_continuousWithinAt (cp t ht))
    have est(t:ℝ)(ht:t∈Ioo l r):DifferentiableAt ℝ F t ∧ |deriv F t|≤C*‖P d‖:=by
      let w:ℂ:=t
      let q:=p ∘ Complex.re
      let g:=fun t:ℝ=>inner ℝ n (X t)-inner ℝ n (b+t • d)
      have nh:Icc l r∈𝓝 t:=mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
      have cpt:ContinuousAt p t:=(cp t (Ioo_subset_Icc_self ht)).continuousAt nh
      have xc:ContinuousAt X t:=(continuousAt_const (y:=a)).smul (coordinateToEuclidean.continuous.continuousAt.comp (s.closedEmbedding.continuous.continuousAt.comp cpt))
      have cg:ContinuousAt g t:=((innerSL ℝ n).continuous.continuousAt.comp xc).sub ((innerSL ℝ n).continuous.continuousAt.comp (continuousAt_const.add (continuousAt_id.smul (continuousAt_const (y:=d)))))
      have eq:∀ᶠ v in 𝓝 t,X v=b+v • d+g v • n:=by
        filter_upwards [nh] with v hv
        exact a_spatial_point_with_prescribed_projection_is_the_exact_normal_displacement_from_its_planar_foot un _ _ (pr v hv)
      have cr:ContinuousAt Complex.re w:=Complex.continuous_re.continuousAt
      obtain ⟨dx,_,_⟩:=a_continuous_transverse_original_radial_material_graph_has_the_actual_scaled_radial_derivative s normal ha (p:=p ∘ Complex.re) (h:=g ∘ Complex.re) (z:=w) b d n (cpt.comp cr) (cg.comp cr) (trans t ht) (cr eq)
      have inc:HasDerivAt ((↑):ℝ→ℂ) 1 t:=Complex.ofRealCLM.hasFDerivAt.hasDerivAt
      have realDx:DifferentiableAt ℝ (s.position ∘ p) t:=(dx.hasFDerivAt.comp_hasDerivAt t inc).differentiableAt
      obtain ⟨df,dfb⟩:=the_vertical_component_of_the_actual_original_end_conjugate_is_differentiable_along_every_regular_material_path_and_its_slope_is_controlled_by_horizontal_speed_times_true_normal_tilt s law un a p (off t (Ioo_subset_Icc_self ht)) realDx
      have dproj:HasDerivAt (P ∘ X) (P d) t:=by
        have h:HasDerivAt (fun v:ℝ=>P (b+v • d)) (P d) t:=by
          exact P.hasFDerivAt.comp_hasDerivAt t (by simpa using ((hasDerivAt_id t).smul_const d).const_add b)
        apply h.congr_of_eventuallyEq
        filter_upwards [nh] with v hv
        exact pr v hv
      refine ⟨df,dfb.trans ?_⟩
      change ‖P _‖*‖deriv (P ∘ X) t‖≤_
      rw [dproj.deriv]
      exact mul_le_mul_of_nonneg_right (tilt t ht) (norm_nonneg _)
    obtain ⟨t,ht,slope⟩:=exists_deriv_eq_slope F strict cF (fun t ht=>(est t ht).1.differentiableWithinAt)
    have eq:F r-F l=deriv F t*(r-l):=((eq_div_iff (sub_ne_zero.mpr strict.ne')).mp slope).symm
    rw [eq,abs_mul,abs_of_pos (sub_pos.mpr strict)]
    exact mul_le_mul_of_nonneg_right (est t ht).2 (sub_nonneg.mpr lr)
  · simp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_real_material_differential_law_for_the_true_end_conjugate_implies_its_continuity_at_every_exterior_point
#print axioms TwoAxisHelicoid.Paper.every_continuous_true_material_graph_over_a_straight_horizontal_segment_costs_at_most_its_projected_span_times_normal_tilt_in_vertical_conjugate_even_with_critical_endpoints
