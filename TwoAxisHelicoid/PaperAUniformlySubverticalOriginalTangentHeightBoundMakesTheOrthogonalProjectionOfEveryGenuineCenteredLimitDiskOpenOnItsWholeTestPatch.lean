import TwoAxisHelicoid.PaperAllOriginalTangentPlanesBecomeUniformlyParallelToEachGenuineSecondarySingularPlaneInsideSufficientlyThinConesExteriorToItsPuncture
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

/-- A strict unit-tangent height cap passes through the original C¹
jets, making the limiting projected material sheet a local diffeomorphism. -/
theorem CenteredOriginalLimitDisk.orthogonal_projection_is_open_on_every_open_patch_with_a_strict_uniform_original_tangential_height_cap
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(Q:CenteredOriginalLimitDisk s q b l)
    (bp:∀i,0<b i){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (n:E3)(unit:‖n‖=1)(U:Set ℂ)(op:IsOpen U)(sub:U⊆ball 0 Q.radius){k:ℝ}(small:k<1):
    let N:=ν ∘ coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection unit
    let F:=fun z=>P (coordinateToEuclidean (Q.position z))
    (∀z∈U,∀ᶠ i in (l:Filter ℕ),∀u:normalReferencePlane (N (Q.parameter i z)),‖u‖=1 → |inner ℝ n (u:E3)|≤k) →
    IsOpen (F '' U) := by
  intro N P F slope
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,zu,rfl⟩
  let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
  let D:=fderiv ℝ Q.position z
  let L:=P.comp (coordinateToEuclidean.comp D)
  have zR:=sub zu
  obtain ⟨_,_,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have bound(v:ℂ):|inner ℝ n (coordinateToEuclidean (D v))|≤k*‖coordinateToEuclidean (D v)‖:=by
    let J:=fun i=>fderiv ℝ (Y i ∘ Q.parameter i) z
    let V:=fun i=>coordinateToEuclidean (J i v)
    have lim:Tendsto V (l:Filter ℕ) (𝓝 (coordinateToEuclidean (D v))):=
      coordinateToEuclidean.continuous.continuousAt.tendsto.comp ((ContinuousLinearMap.apply ℝ (Fin 3→ℝ) v).continuous.continuousAt.tendsto.comp (Q.derivatives.tendsto_at zR))
    apply le_of_tendsto_of_tendsto ((tendsto_const_nhds.inner lim).abs) (tendsto_const_nhds.mul lim.norm)
    filter_upwards [slope z zu] with i cap
    let p:=Q.parameter i z
    have emb:=centeredCurvatureDilation_closedEmbedding s.closedEmbedding (q i) (bp i)
    have re:RegularImmersionChart (Y i) (chartAt ℂ p):=regular_chart_positive_dilation (s.regular_charts p) (bp i) (s.position (q i))
    obtain ⟨A,_,aj⟩:=embedded_surface_parameter_chart_derivative emb.isEmbedding re (mem_chart_source ℂ p) (Q.differentiable i z zR).hasFDerivAt
    have pp:inner ℝ (V i) (N p)=0:=by
      let f:=s.position ∘ (chartAt ℂ p).symm
      have sf:=((s.regular_charts p) _ ((chartAt ℂ p).map_source (mem_chart_source ℂ p))).1
      have der:fderiv ℝ (Y i ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=b i • fderiv ℝ f ((chartAt ℂ p) p):=
        (((sf.differentiableAt (by simp)).hasFDerivAt.sub_const (s.position (q i)))).const_smul (b i) |>.fderiv
      have eq:coordinateToEuclidean (J i v)=b i • coordinateToEuclidean (fderiv ℝ f ((chartAt ℂ p) p) (A v)):=by
        dsimp only [J];rw [←aj,ContinuousLinearMap.comp_apply]
        change coordinateToEuclidean (fderiv ℝ (Y i ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) (A v))=_
        rw [der,smul_apply,map_smul]
      change inner ℝ (coordinateToEuclidean (J i v)) (N p)=0
      rw [eq,real_inner_smul_left]
      exact mul_eq_zero_of_right _ (orth p (A v))
    let v₀:normalReferencePlane (N p):=⟨V i,(normalReferencePlane_mem _ _).mpr pp⟩
    change |inner ℝ n (V i)|≤k*‖V i‖
    by_cases vz:V i=0
    · simp [vz]
    have vp:0<‖V i‖:=norm_pos_iff.mpr vz
    have uv:‖‖V i‖⁻¹ • v₀‖=1:=by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr vp.le)]
      exact inv_mul_cancel₀ vp.ne'
    have be:=cap (‖V i‖⁻¹ • v₀) uv
    change |inner ℝ n (‖V i‖⁻¹ • V i)|≤k at be
    rw [real_inner_smul_right,abs_mul,abs_of_nonneg (inv_nonneg.mpr vp.le),inv_mul_eq_div] at be
    exact (div_le_iff₀ vp).mp be
  have inj:Injective L:=by
    apply (injective_iff_map_eq_zero L).mpr
    intro v zero
    let x:=coordinateToEuclidean (D v)
    have px:P x=P 0:=by rw [map_zero];exact zero
    have eq:=a_spatial_point_with_prescribed_projection_is_the_exact_normal_displacement_from_its_planar_foot unit x 0 px
    simp only [inner_zero_right,sub_zero,zero_add] at eq
    have nx:‖x‖=|inner ℝ n x|:=by conv_lhs=>rw [eq,norm_smul,Real.norm_eq_abs,unit,mul_one]
    have z:x=0:=by
      by_contra nz
      have bnd:=bound v
      change |inner ℝ n x|≤k*‖x‖ at bnd
      rw [←nx] at bnd
      linarith only [bnd,mul_lt_mul_of_pos_right small (norm_pos_iff.mpr nz),one_mul ‖x‖]
    have zeroD:D v=0:=by
      apply surfaceCartesianEquiv.symm.injective
      rw [map_zero]
      exact z
    exact (Q.regular _ zR) (show D v=D 0 by rwa [map_zero])
  let A:ℂ≃L[ℝ]ℂ:=(LinearEquiv.ofBijective L.toLinearMap ⟨inj,LinearMap.surjective_of_injective (f:=L.toLinearMap) inj⟩).toContinuousLinearEquiv
  have fder:HasStrictFDerivAt F (A:ℂ→L[ℝ]ℂ) z:=P.hasStrictFDerivAt.comp z (coordinateToEuclidean.hasStrictFDerivAt.comp z ((Q.analytic z zR).contDiffAt.hasStrictFDerivAt (n:=1) (by simp)))
  rw [←fder.map_nhds_eq_of_equiv]
  exact Filter.image_mem_map (op.mem_nhds zu)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.orthogonal_projection_is_open_on_every_open_patch_with_a_strict_uniform_original_tangential_height_cap
