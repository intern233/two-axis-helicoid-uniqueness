import TwoAxisHelicoid.PaperIfImprovedFiniteOriginalAnnuliControlTheEntireTailToArbitraryAccuracyThenOneFixedUnitPlaneIsPhysicallySampledAtAllOriginalScales
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace
/-- Only the interior of a finite annulus is used by the angular-moment
argument. The two collars can be arbitrarily large fixed multiplicative
factors. The true bounded-ratio normal convergence absorbs both of them. -/
theorem control_of_the_two_true_sampled_normals_at_the_interior_radial_marks_of_each_tracked_annulus_forces_a_unit_plane_physically_sampled_on_the_entire_original_end
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){u:ℝ→E3}
    (U:SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) u)
    (trimmed:∀η>0,∃ε∈Ioc (0:ℝ) η,∃L≥(1:ℝ),∃δ>0,∀a∈Ioo (0:ℝ) δ,∃m:E3,
      coreNormalDistance (u a) m≤ε/4 ∧ ∀R≥L^2,(∀r∈Icc (1:ℝ) R,coreNormalDistance (u (a/r)) m≤ε) →
        coreNormalDistance (u (a/(R/L))) (u (a/L))≤ε/8):
    ∃n:E3,‖n‖=1 ∧ Tendsto (fun r=>coreNormalDistance (u r) n) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) n:=by
  apply narrower_and_narrower_tail_cones_for_true_material_plane_samples_yield_one_fixed_unit_direction_sampled_in_position_and_normal_at_every_original_scale _ _ u U
  intro η hp
  obtain ⟨ε,εb,L,Lb,δg,dg,geom⟩:=trimmed η hp
  have ep:=εb.1
  have lpos:0<L:=zero_lt_one.trans_le Lb
  have sq:L≤L^2:=by nlinarith only [mul_le_mul_of_nonneg_right Lb lpos.le]
  obtain ⟨δc,dc,cmp⟩:=any_two_real_material_central_plane_normal_choices_are_uniformly_close_up_to_sign_across_every_compact_ratio_band_at_all_sufficiently_large_observation_scales s normal U U (lo:=1) (hi:=L^2) zero_lt_one (show 0<ε/16 by positivity)
  obtain ⟨δt,dt,propagate⟩:=on_any_original_unmarked_surface_a_strict_tilt_improvement_on_each_tracked_finite_annulus_gives_one_reference_plane_on_the_entire_outward_tail s normal U ep
  refine ⟨min δg (min δc δt),lt_min dg (lt_min dc dt),?_⟩
  intro a ha
  have ap:=ha.1
  obtain ⟨m,initial,report⟩:=geom a ⟨ap,ha.2.trans_le (min_le_left ..)⟩
  have ac:a<δc:=ha.2.trans_le ((min_le_right ..).trans (min_le_left ..))
  have at':a<δt:=ha.2.trans_le ((min_le_right ..).trans (min_le_right ..))
  have compare(b h:ℝ)(bp:0<b)(ba:b≤a)(hp':0<h)(q:h/b∈Icc (1:ℝ) (L^2)):
      coreNormalDistance (u b) (u h)≤ε/16:=(min_lt_iff.mpr (cmp b ⟨bp,ba.trans_lt ac⟩ h hp' q)).le
  have tobase(r:ℝ)(rr:1≤r)(upper:r≤L^2):coreNormalDistance (u (a/r)) (u a)≤ε/16:=by
    have rpos:0<r:=zero_lt_one.trans_le rr
    apply compare (a/r) a (div_pos ap rpos) (div_le_self ap.le rr) ap
    rw [show a/(a/r)=r by field_simp [ap.ne',rpos.ne']]
    exact ⟨rr,upper⟩
  have inner:=tobase L Lb sq
  have good:=propagate a ⟨ap,at'⟩ m (by linarith only [initial,ep]) (by
    intro R rr tracked
    have rpos:=zero_lt_one.trans_le rr
    by_cases small:R≤L^2
    · have step:=the_chord_distance_between_unoriented_physical_plane_normals_obeys_the_triangle_inequality (u (a/R)) (u a) m
      linarith only [tobase R rr small,initial,step,ep]
    · have upper:coreNormalDistance (u (a/R)) (u (a/(R/L)))≤ε/16:=by
        apply compare _ _ (div_pos ap rpos) (div_le_self ap.le rr) (by positivity)
        rw [show a/(R/L)/(a/R)=L by field_simp [ap.ne',rpos.ne',lpos.ne']]
        exact ⟨Lb,sq⟩
      have bound:=report R (le_of_not_ge small) tracked
      have h₁:=the_chord_distance_between_unoriented_physical_plane_normals_obeys_the_triangle_inequality (u (a/L)) (u a) m
      have h₂:=the_chord_distance_between_unoriented_physical_plane_normals_obeys_the_triangle_inequality (u (a/(R/L))) (u (a/L)) m
      have h₃:=the_chord_distance_between_unoriented_physical_plane_normals_obeys_the_triangle_inequality (u (a/R)) (u (a/(R/L))) m
      linarith only [h₁,h₂,h₃,initial,upper,bound,inner,ep])
  exact ⟨m,(by linarith only [initial,εb.2,ep]),fun r hr=>by linarith only [good r hr,εb.2,ep]⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.control_of_the_two_true_sampled_normals_at_the_interior_radial_marks_of_each_tracked_annulus_forces_a_unit_plane_physically_sampled_on_the_entire_original_end
