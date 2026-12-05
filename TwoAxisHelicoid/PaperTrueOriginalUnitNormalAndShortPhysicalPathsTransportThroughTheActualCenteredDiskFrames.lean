import TwoAxisHelicoid.PaperARealSegmentBetweenTwoPositiveCrossingsOnAnyOriginalPuncturedTorusHitsTheOtherNormalSide
import TwoAxisHelicoid.PaperOriginalCenteredEndDisksCarryTheirIntrinsicBlowupGraphsAtFixedOuterRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

theorem the_true_tube_unit_normal_is_preserved_by_an_actual_dilation_translation_and_orthogonal_frame
    {M:Type*}[TopologicalSpace M][ChartedSpace ℂ M]{Y:M→Fin 3→ℝ}{p:M}{n:E3}
    (norm:TubeUnitNormalAt Y p n)
    (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ))(orth:∀u v,T u ⬝ᵥ T v=u ⬝ᵥ v)
    {a:ℝ}(ap:0<a)(b:Fin 3→ℝ):
    TubeUnitNormalAt (fun q=>T (a • Y q-b)) p (coordinateToEuclidean (T (surfaceCartesianEquiv n))) := by
  obtain ⟨one,e,reg,src,perp⟩:=norm
  let Z:=fun q=>T (a • Y q-b)
  have diff {w:ℂ}(hw:w∈e.target):
      HasFDerivAt (Z ∘ e.symm) (T.toContinuousLinearMap.comp (a • fderiv ℝ (Y ∘ e.symm) w)) w :=
    T.hasFDerivAt.comp w ((((reg w hw).1.differentiableAt (by simp)).hasFDerivAt.const_smul a).sub_const b)
  have rz:RegularImmersionChart Z e:=by
    intro w hw
    refine ⟨T.contDiff.contDiffAt.comp w (((reg w hw).1.const_smul a).sub contDiffAt_const),?_⟩
    rw [(diff hw).fderiv]
    apply T.injective.comp
    intro v₁ v₂ eq
    apply (reg w hw).2
    change a • (fderiv ℝ (Y ∘ e.symm) w v₁)=a • (fderiv ℝ (Y ∘ e.symm) w v₂) at eq
    exact (smul_right_injective _ ap.ne') eq
  refine ⟨(orthogonal_coord_norm_eq orth _).trans ((congrArg _ (surfaceEuclidean_toCartesian n)).trans one),
    e,rz,src,?_⟩
  intro v
  have hw:=e.map_source src
  have old:=perp v
  rw [tube_chart_position_fderiv reg hw] at old
  change inner ℝ n (coordinateToEuclidean (fderiv ℝ (Y ∘ e.symm) (e p) v))=0 at old
  rw [tube_chart_position_fderiv rz hw,(diff hw).fderiv]
  change inner ℝ (coordinateToEuclidean (T (surfaceCartesianEquiv n))) (coordinateToEuclidean (T (a • (fderiv ℝ (Y ∘ e.symm) (e p) v))))=0
  rw [disk_cartesian_inner,orth,←disk_cartesian_inner,surfaceEuclidean_toCartesian,map_smul,real_inner_smul_right,old,mul_zero]

theorem a_short_original_material_path_stays_in_the_true_centered_ball_component
    {M:Type*}[TopologicalSpace M]{X:M→E3}{q p:M}{s t:ℝ}
    (path:HasShortPhysicalPath X q p s)(room:s<t) :
    p∈connectedComponentIn (X ⁻¹' ball (X q) t) q := by
  obtain ⟨γ,K,bound,lip⟩:=path
  have within: ∀u:unitInterval, γ u∈X ⁻¹' ball (X q) t:=by
    intro u
    have unitDist:dist u (0:unitInterval)≤1:=by change dist (u:ℝ) 0≤1;rw [Real.dist_eq,sub_zero,abs_of_nonneg u.2.1];exact u.2.2
    have h:=lip.dist_le_mul u 0
    simp only [Function.comp_apply,γ.source] at h
    exact mem_ball.mpr (h.trans_lt ((mul_le_of_le_one_right K.coe_nonneg unitDist).trans_lt (bound.trans_lt room)))
  have subset:γ '' (univ:Set unitInterval) ⊆ X ⁻¹' ball (X q) t := by rintro _ ⟨u,_,rfl⟩;exact within u
  exact (isPreconnected_univ.image γ γ.continuous.continuousOn).subset_connectedComponentIn
    ⟨0,mem_univ _,γ.source⟩ subset ⟨1,mem_univ _,γ.target⟩

/-- The sign of a continuous nonzero normal component is preserved on
the entire actual spatial component, including when there are other sheets. -/
theorem the_sign_of_a_transverse_material_normal_component_is_constant_on_each_ambient_sheet
    {M E:Type*}[TopologicalSpace M][TopologicalSpace E]{Y:M→E}(emb:IsEmbedding Y)
    {V:Set M}{B:Set E}{f:M→ℝ}(cf:Continuous f)
    (nz:∀w∈V,Y w∈B→f w≠0) {q:M}(inside:q∈V)(inGap:Y q∈B) :
    ∀p:M,Y p∈connectedComponentIn (B ∩ Y '' V) (Y q) → 0 < f q*f p := by
  let S:=connectedComponentIn (B ∩ Y '' V) (Y q)
  have C: IsPreconnected S:=isPreconnected_connectedComponentIn
  have sub:S⊆range Y:=by intro y hy;obtain ⟨p,_,hp⟩:y∈Y '' V:=(connectedComponentIn_subset _ _ hy).2;exact ⟨p,hp⟩
  have pre:IsPreconnected (Y ⁻¹' S):=emb.isInducing.isPreconnected_image.mp (by rw [image_preimage_eq_of_subset sub];exact C)
  have iq:q∈Y ⁻¹' S:=mem_connectedComponentIn ⟨inGap,q,inside,rfl⟩
  have ne(w:M)(hw:w∈Y ⁻¹' S): f w≠0:=by
    obtain ⟨b,⟨v,hv,eq⟩⟩:=connectedComponentIn_subset _ _ hw
    exact nz w (emb.injective eq ▸ hv) b
  have conn:IsPreconnected (f '' (Y ⁻¹' S)):=pre.image _ cf.continuousOn
  intro p hp
  have ip : p∈Y ⁻¹' S:=hp
  rcases lt_or_gt_of_ne (ne q iq) with neg|pos
  · apply mul_pos_of_neg_of_neg neg
    by_contra! h
    obtain ⟨v,hv,z⟩:=conn.Icc_subset (mem_image_of_mem _ iq) (mem_image_of_mem _ ip) (show 0∈Icc (f q) (f p) from ⟨neg.le,h⟩)
    exact ne v hv z
  · apply mul_pos pos
    by_contra! h
    obtain ⟨v,hv,z⟩:=conn.Icc_subset (mem_image_of_mem _ ip) (mem_image_of_mem _ iq) (show 0∈Icc (f p) (f q) from ⟨h,pos.le⟩)
    exact ne v hv z
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_tube_unit_normal_is_preserved_by_an_actual_dilation_translation_and_orthogonal_frame
#print axioms TwoAxisHelicoid.Paper.a_short_original_material_path_stays_in_the_true_centered_ball_component
#print axioms TwoAxisHelicoid.Paper.the_sign_of_a_transverse_material_normal_component_is_constant_on_each_ambient_sheet

