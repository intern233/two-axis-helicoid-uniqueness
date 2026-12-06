import TwoAxisHelicoid.PaperEveryFarLowNonnegativeOriginalHeightMarkHasATrueMaterialPathToHeightZeroInTheSameProjectedCylinderAndAnArbitrarilyNarrowPrescribedHeightCone
import TwoAxisHelicoid.PaperAllOriginalMaterialInOneFixedUnscaledEquatorialConeHasArbitrarilySmallPhysicalPolarNormalErrorAndRadiusWeightedCurvatureOutsideOneUniformCylinder
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace

/-- A connected material path on the mark's own physical cylinder reaches
height zero. The absolute normal component is arbitrarily near one along
the entire path, with the very same sign as at its specified initial point. -/
theorem every_distant_low_original_mark_reaches_height_zero_on_its_own_projection_cylinder_inside_an_arbitrarily_thin_height_cone_with_the_same_measured_oriented_normal_polar_cap_throughout
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m)
    {ε τ:ℝ}(ep:0<ε)(tp:0<τ):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection mu
    let r:=fun p:s.carrier=>‖P (X p)‖
    let h:=fun p:s.carrier=>inner ℝ (X p) m
    let ν:=fun p:s.carrier=>inner ℝ (N (X p)) m
    ∃R>0,∃η>0,∀p:s.carrier,R≤r p→|h p|≤η*r p→∃q:s.carrier,h q=0 ∧
      JoinedIn {v:s.carrier|r v=r p ∧ |h v|<ε*r p ∧ 1-τ< |ν v| ∧ 0<ν p*ν v} p q:=by
  intro X P r h ν
  have minus:‖-m‖=1:=by rw [norm_neg,mu]
  have inv:=reversing_the_orientation_of_a_fixed_original_plane_preserves_every_actual_normal_and_material_sampling_limit fixed
  obtain ⟨α,ap,control⟩:=in_one_fixed_physical_equatorial_cone_of_the_original_surface_the_material_polar_normal_error_and_radius_weighted_curvature_simultaneously_tend_uniformly_to_zero s normal mu fixed
  let σ:=min ε α
  have sp:0<σ:=lt_min ep ap
  let δ:=min (τ/2) (1/4)
  have dp:0<δ:=lt_min (half_pos tp) (by norm_num)
  obtain ⟨S,Sp,bound⟩:=control δ dp
  obtain ⟨B,bp,d,d_pos,plus⟩:=each_far_nonnegative_original_mark_in_a_sufficiently_thin_equatorial_cone_joins_height_zero_on_its_own_fixed_projection_cylinder_inside_any_prescribed_larger_cone s normal mu fixed sp
  obtain ⟨C,cp,e,e_pos,negative⟩:=each_far_nonnegative_original_mark_in_a_sufficiently_thin_equatorial_cone_joins_height_zero_on_its_own_fixed_projection_cylinder_inside_any_prescribed_larger_cone s normal minus inv sp
  refine ⟨max S (max B C),Sp.trans_le (le_max_left ..),min d e,lt_min d_pos e_pos,?_⟩
  intro p far low
  have radius:0<r p:=Sp.trans_le ((le_max_left ..).trans far)
  let D:={v:s.carrier|r v=r p ∧ |h v|<σ*r p}
  have raw:∃q:s.carrier,h q=0 ∧ JoinedIn D p q:=by
    rcases le_or_gt 0 (h p) with pos|neg
    · exact plus p ((le_max_left B C).trans ((le_max_right ..).trans far)) pos ((le_abs_self _).trans (low.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) radius.le)))
    · have opp(v:s.carrier):‖concentrationPlaneProjection minus (X v)‖=r v:=reversing_the_orientation_of_an_actual_spatial_plane_preserves_the_norm_of_its_physical_horizontal_projection mu minus _
      have flip(v:s.carrier):inner ℝ (X v) (-m)= -h v:=inner_neg_right _ _
      have fc:C≤‖concentrationPlaneProjection minus (X p)‖:=opp p ▸ ((le_max_right B C).trans ((le_max_right ..).trans far))
      have nh:0≤ inner  ℝ (X p) (-m):=flip p ▸ neg_nonneg.mpr neg.le
      have fit:inner ℝ (X p) (-m)≤e*‖concentrationPlaneProjection minus (X p)‖:=by
        rw [flip,opp]
        exact (neg_le_abs _).trans (low.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) radius.le))
      obtain ⟨q,zero,path⟩:=negative p fc nh fit
      change inner ℝ (X q) (-m)=0 at zero
      rw [flip,neg_eq_zero] at zero
      refine ⟨q,zero,path.mono ?_⟩
      intro z mem
      change ‖concentrationPlaneProjection minus (X z)‖=‖concentrationPlaneProjection minus (X p)‖ ∧ |inner ℝ (X z) (-m)|<σ*‖concentrationPlaneProjection minus (X p)‖ at mem
      change r z=r p ∧ |h z|<σ*r p
      simpa only [opp,flip,abs_neg] using mem
  obtain ⟨q,zero,γ,stays⟩:=raw
  have polar(t:unitInterval):1-τ< |ν (γ t)| ∧ ν (γ t)≠0:=by
    obtain ⟨eq,lim⟩:=stays t
    have f:S≤r (γ t):=eq ▸ (le_max_left ..).trans far
    have cap:|h (γ t)|≤α*r (γ t):=by rw [eq];exact lim.le.trans (mul_le_mul_of_nonneg_right (min_le_right ε α) radius.le)
    have tilt:‖N (X (γ t))-m‖≤δ ∨ ‖N (X (γ t))+m‖≤δ:=(bound (γ t) f cap).2.imp LT.lt.le LT.lt.le
    have hr:1-δ≤|ν (γ t)|:=(near_either_fixed_normal_pole_the_vertical_component_is_separated_from_zero_and_the_horizontal_component_is_small mu tilt).1
    exact ⟨by linarith only [hr,min_le_left (τ/2) (1/4:ℝ),tp],abs_pos.mp (by linarith only [hr,min_le_right (τ/2) (1/4:ℝ)])⟩
  obtain ⟨nc,_,_⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have vc:Continuous ν:=nc.inner continuous_const
  have nz:ν p≠0:=by simpa only [γ.source] using (polar 0).2
  have sign(t:unitInterval):0<ν p*ν (γ t):=by
    let g:=fun t:unitInterval=>ν p*ν (γ t)
    have gc:Continuous g:=continuous_const.mul (vc.comp γ.continuous)
    have start:0<g 0:=by change 0<ν p*ν (γ 0);rw [γ.source];exact mul_self_pos.mpr nz
    by_contra! bad
    obtain ⟨k,equal⟩:=intermediate_value_univ (f:=g) t 0 gc (show 0∈Icc (g t) (g 0) from ⟨bad,start.le⟩)
    exact mul_ne_zero nz (polar k).2 equal
  refine ⟨q,zero,γ,?_⟩
  intro t
  exact ⟨(stays t).1,(stays t).2.trans_le (mul_le_mul_of_nonneg_right (min_le_left ε α) radius.le),(polar t).1,sign t⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_distant_low_original_mark_reaches_height_zero_on_its_own_projection_cylinder_inside_an_arbitrarily_thin_height_cone_with_the_same_measured_oriented_normal_polar_cap_throughout
