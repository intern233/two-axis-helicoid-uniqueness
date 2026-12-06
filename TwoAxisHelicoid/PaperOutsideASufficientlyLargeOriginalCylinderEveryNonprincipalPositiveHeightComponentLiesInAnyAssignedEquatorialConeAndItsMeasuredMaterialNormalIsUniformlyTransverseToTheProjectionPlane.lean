import TwoAxisHelicoid.PaperAboveEveryFixedFloorOneActualPositiveSuperlevelComponentOfAnUnmarkedOriginalSurfaceCapturesAllSufficientlyDistantMaterialOfEveryPositiveHeightConeAboutItsFixedPlaneNormal
import TwoAxisHelicoid.PaperAtEveryFixedFarPhysicalEquatorialAnnulusOfAnOriginalUnmarkedMinimalTorusAllDistinctMaterialSheetsHaveACommonPositiveTrueHeightSeparationAcrossAllItsFibers
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace

theorem beyond_one_far_cylinder_all_nonprincipal_original_superlevel_material_lies_in_any_prescribed_thin_equatorial_cone_and_has_true_horizontal_projection_transverse_to_its_normal
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m)(c:ℝ):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection mu
    let H:=fun v:s.carrier=>inner ℝ (X v) m
    ∃o:s.carrier,c<H o ∧ ∀ε>0,∃R>0,∀p:s.carrier,R≤‖P (X p)‖→c<H p→p∉connectedComponentIn {q:s.carrier|c<H q} o→
      |H p|<ε*‖P (X p)‖ ∧ inner ℝ m (N (X p))≠0:=by
  intro X P H
  obtain ⟨o,ho,cone⟩:=above_every_fixed_height_floor_one_original_superlevel_component_of_an_unmarked_surface_contains_all_sufficiently_high_material_in_every_positive_cone_around_the_fixed_spiral_axis s normal mu fixed c
  have choice:=a_fixed_unit_plane_physically_sampled_at_all_scales_is_itself_a_constant_choice_of_the_original_sampled_plane X _ mu fixed
  obtain ⟨η,ηp,go⟩:=at_each_single_fixed_physical_radius_in_any_tracked_annulus_all_original_material_inside_its_invariant_height_cone_approaches_the_same_actually_sampled_plane_to_arbitrarily_high_accuracy_independent_of_the_tracking_tolerance s normal choice
  obtain ⟨δ,δp,all⟩:=go η ⟨ηp,le_rfl⟩ (1/8) (by norm_num)
  let a:=δ/2
  have ap:0<a:=half_pos δp
  have ab:a∈Ioo (0:ℝ) δ:=⟨ap,half_lt_self δp⟩
  refine ⟨o,ho,?_⟩
  intro ε ep
  let σ:=min ε η
  have σp:0<σ:=lt_min ep ηp
  obtain ⟨T,tp,hot⟩:=cone (1+1/σ)
  let R:=max (1/a) ((T+|c|+1)/σ)
  have rp:0<R:=(one_div_pos.mpr ap).trans_le (le_max_left _ _)
  refine ⟨R,rp,?_⟩
  intro p far above outside
  let r:=‖P (X p)‖
  have scale:1≤a*r:=by have hd:1/a≤r:=(le_max_left ..).trans far;exact mul_comm r a ▸ (div_le_iff₀ ap).mp hd
  have bound:T+|c|+1≤r*σ:=(div_le_iff₀ σp).mp ((le_max_right ..).trans far)
  have full:‖X p‖≤r+|H p|:=by
    have decomp:concentrationPlaneInclusion mu (P (X p))+H p • m=X p:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map mu (Or.inl (rfl:(1:ℝ)=1))).1 _
    calc ‖X p‖=‖concentrationPlaneInclusion mu (P (X p))+H p • m‖:=congrArg norm decomp.symm
         _≤_:= (norm_add_le _ _).trans_eq (by rw [(concentrationPlaneProjection_properties mu).2.2.2,norm_smul,Real.norm_eq_abs,mu,mul_one])
  have tiny:|H p|<σ*r:=by
    apply abs_lt.mpr
    constructor
    · rw [mul_comm σ r];linarith only [above,neg_abs_le c,bound,tp]
    · by_contra! high
      have ht:T≤H p:=by rw [mul_comm] at high;linarith only [bound,high,abs_nonneg c]
      have pos:0<H p:=tp.trans_le ht
      have radius:r≤H p/σ:=(le_div_iff₀ σp).mpr (mul_comm r σ ▸ high)
      apply outside (hot p ht _)
      rw [abs_of_pos pos] at full
      calc ‖X p‖≤r+H p:=full
           _≤H p/σ+H p:=by linarith only [radius]
           _=(1+1/σ)*H p:=by ring
  have nr:‖P (a • X p)‖=a*r:=by rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ap]
  have hw:|inner ℝ (a • X p) m|≤8*η*(a*r):=by
    rw [real_inner_smul_left,abs_mul,abs_of_pos ap]
    have t:|H p|≤η*r:=tiny.le.trans (mul_le_mul_of_nonneg_right (min_le_right ε η) (norm_nonneg _))
    change a*|H p|≤_
    calc a*|H p|≤a*(η*r):=mul_le_mul_of_nonneg_left t ap.le
         _≤_:=by nlinarith only [show 0≤a*(η*r) from mul_nonneg ap.le (mul_nonneg ηp.le (norm_nonneg _))]
  have pole:=(all a ab (a*r) scale m mu (Or.inl (by rw [sub_self,norm_zero];exact ηp.le)) p nr hw).2
  have hg:‖N (X p)-m‖≤2*(1/8:ℝ) ∨ ‖N (X p)+m‖≤2*(1/8:ℝ):=pole.imp (fun v=>v.le.trans (by norm_num)) (fun v=>v.le.trans (by norm_num))
  have size:=(near_either_fixed_normal_pole_the_vertical_component_is_separated_from_zero_and_the_horizontal_component_is_small mu hg).1
  refine ⟨tiny.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)),?_⟩
  intro eq;rw [real_inner_comm,eq,abs_zero] at size;norm_num at size
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.beyond_one_far_cylinder_all_nonprincipal_original_superlevel_material_lies_in_any_prescribed_thin_equatorial_cone_and_has_true_horizontal_projection_transverse_to_its_normal
