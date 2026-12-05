import TwoAxisHelicoid.PaperEachSmallJordanDiskInAGivenPunctureChartCutsOffAnActualRelativelyCompactMaterialCoreWithNoOtherBoundary
import TwoAxisHelicoid.PaperAnExactSeparatingProjectionCircleUsesOnlyTheNormalAndHeightOfTheDistinguishedMaterialComponent
import TwoAxisHelicoid.PaperEveryEscapingClosedMaterialSeparatorAroundOneFixedPointHasPhysicalLengthOverInnerRadiusTendingToInfinity
import TwoAxisHelicoid.PaperEveryTransverseMaterialLiftOfOneProjectedCircleHasUniformTruePhysicalSpeedOverOneFullTurn
import TwoAxisHelicoid.MarkedTorusPunctureCoordinate
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology NNReal ENNReal RealInnerProductSpace unitInterval

/-- On each sufficiently large scale where the distinguished component is thin in one
direction, some material normal in its surrounding shell makes a large angle with that
direction. A transverse ring would produce an impossibly short separator of a fixed point. -/
theorem on_every_late_flat_core_scale_a_point_of_that_same_core_component_has_a_normal_far_from_the_plane_normal
    (s:PaperSurface)(core:s.carrier){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {n:E3}(un:‖n‖=1):
    let X:=coordinateToEuclidean ∘ s.position
    ∃b>0,∀a:ℝ,0<a→a<b→let Y:=fun q:s.carrier=>a • X q
      let V:=connectedComponentIn (Y ⁻¹' ball 0 4) core
      (∀q∈V,|inner ℝ (Y q) n|<1/8)→
      ∃q∈V,1/2≤‖Y q‖ ∧ ‖Y q‖≤2 ∧ |inner ℝ n (N (X q))|≤1/2:=by
  classical
  intro X
  let j:=s.topologicalType
  let _ : LocallyCompactSpace (PuncturedPeriodTorus s.modelTorus):=ChartedSpace.locallyCompactSpace ℂ _
  obtain ⟨E,_⟩:=marked_torus_puncture_coordinate s.modelTorus
  obtain ⟨δ,dp,cut⟩:=small_coordinate_disks_enclosing_the_puncture_cut_off_relatively_compact_original_open_cores_with_the_given_boundary
    j E (isCompact_singleton (x:=core))
  obtain ⟨b,bp,circle⟩:=a_locally_transverse_flat_core_component_carries_an_exact_projected_material_circle_using_only_its_own_normals s core normal j E un dp
  obtain ⟨B,Bp,wall⟩:=actual_material_separators_around_one_fixed_point_have_superlinear_physical_length_at_every_sufficiently_large_inner_radius s core 32
  refine ⟨min b B⁻¹,lt_min bp (inv_pos.mpr Bp),?_⟩
  intro a ap small Y V thin
  by_contra! no
  have trans(q:s.carrier)(v:q∈V)(lo:1/2≤‖Y q‖)(hi:‖Y q‖≤2):1/2< |inner ℝ n (N (X q))|:=no q v lo hi
  obtain ⟨g,emb,F,owns,tiny,hit⟩:=circle a ap (small.trans_le (min_le_left _ _)) thin trans
  have normg(z):1≤‖Y (g z)‖ ∧ ‖Y (g z)‖≤2:=⟨(hit z).2.2.2.2.1,(hit z).2.2.2.2.2.1⟩
  obtain ⟨Ω,op,compact,inside,edge⟩:=cut F owns tiny g (fun z=>⟨(hit z).1,(hit z).2.1⟩)
  let γ:C(unitInterval,s.carrier):=⟨fun t=>g (complexCircleTraversal (t:ℝ)),emb.continuous.comp
    (complexCircleTraversal_continuous.comp continuous_subtype_val)⟩
  have e:frontier Ω⊆range γ:=by
    intro p hp
    obtain ⟨z,rfl⟩:=edge hp
    obtain ⟨t,ht,eq⟩:=complexCircleTraversal_covers z
    exact ⟨⟨t,ht⟩,congrArg g eq⟩
  have far(t:unitInterval):a⁻¹≤‖X (γ t)‖:=by
    apply (inv_le_iff_one_le_mul₀ ap).mpr
    have near:= (normg (complexCircleTraversal (t:ℝ))).1
    change 1≤‖a • X (γ t)‖ at near
    rwa [norm_smul,Real.norm_of_nonneg ap.le,mul_comm] at near
  have large:B≤a⁻¹:=((lt_inv_comm₀ Bp ap).mpr (small.trans_le (min_le_right _ _))).le
  have lower:=wall a⁻¹ large Ω op compact (inside (mem_singleton core)) γ e far
  have upper:= (a_single_transverse_lift_of_the_unit_projection_circle_has_physical_speed_at_most_thirty_two s normal ap un
    g emb.continuous (fun z=>(hit z).2.2.1) (fun z=>(trans _ (hit z).2.2.2.2.2.2 (le_trans (by norm_num) (normg z).1) (normg z).2).le)).2
  let Z:=Y ∘ γ
  change eVariationOn Z univ≤32 at upper
  let U:=fun y:E3=>a⁻¹ • y
  have lip:LipschitzWith ‖a⁻¹‖₊ U:=LipschitzWith.of_dist_le_mul (by
    intro v w
    simp only [U,dist_eq_norm,←smul_sub,norm_smul,coe_nnnorm,le_refl])
  have reweight:U ∘ Z=X ∘ γ:=by funext t;change a⁻¹ • (a • X (γ t))=X (γ t);rw [smul_smul,inv_mul_cancel₀ ap.ne',one_smul]
  have scale:=lip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ Z (univ:Set unitInterval))
  rw [reweight] at scale
  have coeff:(‖a⁻¹‖₊:ℝ≥0∞)*32=ENNReal.ofReal (32*a⁻¹):=by
    rw [mul_comm (32:ℝ),ENNReal.ofReal_mul (inv_nonneg.mpr ap.le)]
    have h:ENNReal.ofReal a⁻¹=(‖a⁻¹‖₊:ℝ≥0∞):=by
      change (Real.toNNReal a⁻¹:ℝ≥0∞)=((‖a⁻¹‖₊:ℝ≥0):ℝ≥0∞)
      apply congrArg ENNReal.ofNNReal
      apply Subtype.ext
      simp [Real.coe_toNNReal _ (inv_nonneg.mpr ap.le),abs_of_pos ap]
    rw [h];norm_num
  rw [←coeff] at lower
  exact lower.not_ge (scale.trans (mul_le_mul_right upper _))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_every_late_flat_core_scale_a_point_of_that_same_core_component_has_a_normal_far_from_the_plane_normal
