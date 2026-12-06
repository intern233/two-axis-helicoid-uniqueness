import TwoAxisHelicoid.PaperTwoRealTransverseOriginalCartesianMaterialDisksOverOneRoundBaseFromAnyTwoSheetsSharingThatProjectionGiveAHeightGapProportionalBoundForTheirMeasuredPhysicalNormalSlopes
import TwoAxisHelicoid.PaperUniformProjectedEquatorialGraphDisksThroughAllOriginalSeedsInAFixedSphericalShellCarryArbitrarilySmallHeightsOnOneScaleIndependentRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology RealInnerProductSpace ContDiff
theorem in_one_fixed_positive_equatorial_cone_on_every_far_original_fiber_the_difference_of_any_two_physical_normal_slopes_times_their_common_projected_radius_is_uniformly_bounded_by_their_actual_vertical_height_difference
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection mu
    let H(p:s.carrier):=inner ℝ (X p) m
    let S(p:s.carrier):=cartesianSlopeFromPhysicalNormal mu (N (X p))
    ∃d>0,∃R₀>0,∃K>0,∀p q:s.carrier,
      let R:=‖P (X p)‖
      R₀<R → P (X q)=P (X p) → |H p|≤d*R → |H q|≤d*R →
        R*‖S q-S p‖≤K*|H q-H p|:=by
  intro X P H S
  have choice:=a_fixed_unit_plane_physically_sampled_at_all_scales_is_itself_a_constant_choice_of_the_original_sampled_plane X _ mu fixed
  obtain ⟨θ,θp,go⟩:=every_unmarked_original_surface_has_one_fixed_positive_spatial_equatorial_aperture_independent_of_accuracy_on_which_all_material_curvatures_and_gauss_line_tilts_flatten_at_all_far_scales s normal choice
  obtain ⟨δ,δp,all⟩:=go (1/2) (by norm_num) 2 (1/8) (by norm_num)
  let d:=min (θ/32) (1/64)
  have dp:0<d:=lt_min (by positivity) (by norm_num)
  have dθ:d≤θ/32:=min_le_left .. 
  have ds:d≤1/64:=min_le_right ..
  refine ⟨d,dp,δ⁻¹,inv_pos.mpr δp,sublinearSepSheetGradientConstant/d,div_pos sublinearSepSheetGradientConstant_pos dp,?_⟩
  intro p q R far same hp hq
  have rp:0<R:=(inv_pos.mpr δp).trans far
  let a:=R⁻¹
  have ap:0<a:=inv_pos.mpr rp
  have ab:a∈Ioo (0:ℝ) δ:=⟨ap,by dsimp only [a];simpa only [inv_inv] using (inv_lt_inv₀ rp (inv_pos.mpr δp)).mpr far⟩
  let Y:=fun v:s.carrier=>a • X v
  let h(v:s.carrier):=inner ℝ (Y v) m
  let x:=P (Y p)
  have same':P (Y q)=x:=by change P (a • X q)=P (a • X p);rw [map_smul,map_smul,same]
  have distx:‖x‖=1:=by change ‖P (a • X p)‖=1;rw [map_smul,norm_smul,Real.norm_of_nonneg ap.le];change R⁻¹*R=1;exact inv_mul_cancel₀ rp.ne'
  have scale(v:s.carrier):h v=a*H v:=real_inner_smul_left .. 
  have hsmall(v:s.carrier)(low:|H v|≤d*R):|h v|≤d:=by
    rw [scale,abs_mul,abs_of_pos ap]
    calc a*|H v|≤a*(d*R):=mul_le_mul_of_nonneg_left low ap.le
         _=d:=by dsimp only [a];field_simp
  have disk(v:s.carrier)(foot:P (Y v)=x)(low:|h v|≤d):
      ∃F:ℂ→s.carrier,F x=v ∧ ContinuousOn F (ball x d) ∧ ∀z∈ball x d,
      P (Y (F z))=z ∧ (‖N (X (F z))-m‖≤1/8 ∨ ‖N (X (F z))+m‖≤1/8):=by
    have rad:1≤‖Y v‖:=by
      have short:‖P (Y v)‖≤‖Y v‖:=(concentrationPlaneProjection_properties mu).2.2.1 (Y v)
      rwa [foot,distx] at short
    have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map mu (Or.inl (rfl:(1:ℝ)=1))).1 (Y v)
    have high:‖Y v‖≤1+d:=by
      have tr:=norm_add_le (concentrationPlaneInclusion mu (P (Y v))) (h v • m)
      rw [show concentrationPlaneInclusion mu (P (Y v))+h v • m=Y v from dec,(concentrationPlaneProjection_properties mu).2.2.2,foot,distx,show ‖h v • m‖=|h v| by rw [norm_smul,Real.norm_eq_abs,mu,mul_one]] at tr
      linarith only [tr,low]
    have near(w:s.carrier)(close:dist (Y w) (Y v)<5*d):‖N (X w)-m‖≤1/8 ∨ ‖N (X w)+m‖≤1/8:=by
      have tr:=norm_le_norm_add_norm_sub (Y w) (Y v)
      have tr':=norm_le_norm_add_norm_sub (Y v) (Y w)
      have geom:‖Y w‖∈Icc (1/2:ℝ) 2:=by rw [←dist_eq_norm] at tr tr';rw [dist_comm (Y v) (Y w)] at tr';constructor <;> linarith only [tr,tr',rad,high,ds,close]
      have cs:|h w-h v|≤dist (Y w) (Y v):=by simpa only [h,←inner_sub_left,dist_eq_norm,mu,mul_one] using abs_real_inner_le_norm (Y w-Y v) m
      have boundh:=abs_add_le (h w-h v) (h v)
      rw [sub_add_cancel] at boundh
      have cone:|inner ℝ (a • X w) m|≤θ*‖a • X w‖:=by
        change |h w|≤θ*‖Y w‖
        have tlo:θ*(1/2:ℝ)≤θ*‖Y w‖:=mul_le_mul_of_nonneg_left geom.1 θp.le
        linarith only [boundh,low,close,cs,dθ,tlo,θp]
      exact ((all a ab w geom cone).2).imp le_of_lt le_of_lt
    obtain ⟨F,cf,fv,geo,_⟩:=a_physical_buffer_with_small_true_gauss_line_tilt_yields_a_projected_original_disk_through_its_material_seed_whose_entire_height_is_lipschitz_with_four_times_that_tilt s normal ap mu v dp (by norm_num:0<(1/8:ℝ)) (by norm_num) near
    change ContinuousOn F (ball (P (Y v)) d) at cf
    change F (P (Y v))=v at fv
    change ∀z∈ball (P (Y v)) d,dist (Y (F z)) (Y v)<5*d ∧ P (Y (F z))=z at geo
    rw [foot] at cf fv geo
    exact ⟨F,fv,cf,fun z hz=>⟨(geo z hz).2,near _ (geo z hz).1⟩⟩
  obtain ⟨F,fx,cf,ff⟩:=disk p rfl (hsmall p hp)
  obtain ⟨G,gx,cg,gg⟩:=disk q same' (hsmall q hq)
  have est:= the_physical_normal_slopes_of_any_two_shallow_material_sections_of_the_original_surface_over_the_same_actual_cartesian_disk_differ_by_at_most_a_universal_constant_times_their_true_vertical_separation_divided_by_the_disk_radius s normal mu ap dp x F G (by intro L mem;rcases Set.mem_insert_iff.mp mem with rfl|hh;exact ⟨cf,ff⟩;have eq:L=G:=Set.mem_singleton_iff.mp hh;subst L;exact ⟨cg,gg⟩)
  change ‖S (G x)-S (F x)‖≤ sublinearSepSheetGradientConstant*|h (G x)-h (F x)|/d at est
  rw [gx,fx,scale,scale,←mul_sub,abs_mul,abs_of_pos ap] at est
  have pos:=mul_le_mul_of_nonneg_left est rp.le
  calc R*‖S q-S p‖≤R*(sublinearSepSheetGradientConstant*(a*|H q-H p|)/d):=pos
       _=(sublinearSepSheetGradientConstant/d)*|H q-H p|:=by dsimp only [a];field_simp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.in_one_fixed_positive_equatorial_cone_on_every_far_original_fiber_the_difference_of_any_two_physical_normal_slopes_times_their_common_projected_radius_is_uniformly_bounded_by_their_actual_vertical_height_difference
