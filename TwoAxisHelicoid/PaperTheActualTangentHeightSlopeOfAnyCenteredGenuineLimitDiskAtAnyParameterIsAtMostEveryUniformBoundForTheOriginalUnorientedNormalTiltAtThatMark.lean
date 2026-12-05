import TwoAxisHelicoid.PaperAllActualOriginalNormalsNearEveryCurvatureRegularPointOfAnyCenteredGenuineLimitDiskConvergeLocallyToItsUnorientedTangentNormalWithoutAnAtlas
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff Manifold
/-- An unoriented tilt estimate for the actual material normals passes
to every direction in the physical derivative of the genuine limit disk. -/
theorem CenteredOriginalLimitDisk.all_its_spatial_tangent_height_slopes_are_controlled_by_the_original_unoriented_normal_tilt_on_its_material_parameters
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(Q:CenteredOriginalLimitDisk s q b l)
    (bp:∀i,0<b i){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {u:ℂ}(iu:u∈ball (0:ℂ) Q.radius)(n:E3)(k:ℝ):
    let N:=ν ∘ coordinateToEuclidean ∘ s.position
    let X:=coordinateToEuclidean ∘ Q.position
    (∀ᶠ i in (l:Filter ℕ),‖N (Q.parameter i u)-n‖≤k ∨ ‖N (Q.parameter i u)+n‖≤k) →
    ∀v:ℂ,|inner ℝ n (fderiv ℝ X u v)|≤k*‖fderiv ℝ X u v‖ := by
  intro N X ang v
  obtain ⟨_,_,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
  let J:=fun i=>fderiv ℝ (Y i ∘ Q.parameter i) u
  let raw:=fun i=>coordinateToEuclidean (J i v)
  have diff:=coordinateToEuclidean.hasFDerivAt.comp u (Q.analytic u iu).differentiableAt.hasFDerivAt
  have limit:Tendsto raw (l:Filter ℕ) (𝓝 (fderiv ℝ X u v)):=by
    rw [diff.fderiv]
    exact coordinateToEuclidean.continuous.continuousAt.tendsto.comp
      ((ContinuousLinearMap.apply ℝ (Fin 3→ℝ) v).continuous.continuousAt.tendsto.comp (Q.derivatives.tendsto_at iu))
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.inner limit).abs (tendsto_const_nhds.mul limit.norm)
  filter_upwards [ang] with i tilt
  let p:=Q.parameter i u
  have emb:=(centeredCurvatureDilation_closedEmbedding s.closedEmbedding (q i) (bp i)).isEmbedding
  have reg:RegularImmersionChart (Y i) (chartAt ℂ p):=regular_chart_positive_dilation (s.regular_charts p) (bp i) _
  obtain ⟨A,_,jet⟩:=embedded_surface_parameter_chart_derivative emb reg (mem_chart_source ℂ p) (Q.differentiable i u iu).hasFDerivAt
  have ort:inner ℝ (raw i) (N p)=0:=by
    let f:=s.position ∘ (chartAt ℂ p).symm
    have sf:=((s.regular_charts p) _ ((chartAt ℂ p).map_source (mem_chart_source ℂ p))).1
    have der:fderiv ℝ (Y i ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=b i • fderiv ℝ f ((chartAt ℂ p) p):=
      (((sf.differentiableAt (by simp)).hasFDerivAt.sub_const (s.position (q i)))).const_smul (b i) |>.fderiv
    change inner ℝ (coordinateToEuclidean (fderiv ℝ (Y i ∘ Q.parameter i) u v)) (N p)=0
    rw [←jet,ContinuousLinearMap.comp_apply]
    change inner ℝ (coordinateToEuclidean (fderiv ℝ (Y i ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) (A v))) (N p)=0
    rw [der,smul_apply,map_smul,real_inner_smul_left]
    exact mul_eq_zero_of_right _ (orth p (A v))
  change |inner ℝ n (raw i)|≤k*‖raw i‖
  rw [real_inner_comm]
  rcases tilt with plus|minus
  · have h:=abs_real_inner_le_norm (raw i) (n-N p)
    rw [inner_sub_right,ort,sub_zero,norm_sub_rev n (N p)] at h
    exact h.trans ((mul_le_mul_of_nonneg_left plus (norm_nonneg _)).trans_eq (mul_comm _ _))
  · have h:=abs_real_inner_le_norm (raw i) (N p+n)
    rw [inner_add_right,ort,zero_add] at h
    exact h.trans ((mul_le_mul_of_nonneg_left minus (norm_nonneg _)).trans_eq (mul_comm _ _))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.all_its_spatial_tangent_height_slopes_are_controlled_by_the_original_unoriented_normal_tilt_on_its_material_parameters
