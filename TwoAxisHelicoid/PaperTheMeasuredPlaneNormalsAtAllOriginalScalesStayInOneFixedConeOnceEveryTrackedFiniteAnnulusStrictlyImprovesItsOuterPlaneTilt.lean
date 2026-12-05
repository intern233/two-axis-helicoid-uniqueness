import TwoAxisHelicoid.PaperOnAnUnmarkedOriginalSurfaceEveryChoiceOfPhysicallySampledCentralPlaneNormalsVariesArbitrarilyLittleAcrossEveryUniformlyBoundedRatioOfSufficientlyLargeSpatialScales
import TwoAxisHelicoid.CoreSheetPlaneConvergence
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology
open scoped Topology
theorem the_chord_distance_between_unoriented_physical_plane_normals_is_symmetric (x y:E3):coreNormalDistance x y=coreNormalDistance y x:=by
  unfold coreNormalDistance
  rw [norm_sub_rev,add_comm]
theorem the_chord_distance_between_unoriented_physical_plane_normals_obeys_the_triangle_inequality(x y z:E3):
    coreNormalDistance x z≤coreNormalDistance x y+coreNormalDistance y z:=by
  have tri(a b c:E3):‖a-c‖≤‖a-b‖+‖b-c‖:=by simpa only [dist_eq_norm] using dist_triangle a b c
  unfold coreNormalDistance
  by_cases xy:‖x-y‖≤‖x+y‖ <;> by_cases yz:‖y-z‖≤‖y+z‖
  · rw [min_eq_left xy,min_eq_left yz];exact (min_le_left _ _).trans (tri x y z)
  · rw [min_eq_left xy,min_eq_right (le_of_not_ge yz)]
    exact (min_le_right _ _).trans (by simpa only [sub_neg_eq_add] using tri x y (-z))
  · rw [min_eq_right (le_of_not_ge xy),min_eq_left yz]
    have h:=tri x (-y) (-z)
    rw [sub_neg_eq_add,sub_neg_eq_add,neg_sub_neg,norm_sub_rev z y] at h
    exact (min_le_right _ _).trans h
  · rw [min_eq_right (le_of_not_ge xy),min_eq_right (le_of_not_ge yz)]
    have h:=tri x (-y) z
    rw [sub_neg_eq_add,show -y-z= -(y+z) by abel,norm_neg] at h
    exact (min_le_left _ _).trans h

private theorem extend_tilt_over_successive_doubled_radius_intervals (D:ℝ→ℝ){ε:ℝ}(base:D 1≤ε)
    (jump:∀s≥1,∀r∈Icc s (2*s),D r≤D s+ε/2)
    (improve:∀R≥1,(∀r∈Icc (1:ℝ) R,D r≤ε)→D R≤ε/2):∀R≥1,D R≤ε/2:=by
  have windows(n:ℕ):∀r∈Icc (1:ℝ) (2^n),D r≤ε:=by
    induction n with
    | zero=>intro r hr;simpa only [pow_zero,le_antisymm hr.2 hr.1] using base
    | succ n ih=>
      have one:1≤(2:ℝ)^n:=one_le_pow₀ (by norm_num)
      have last:=improve (2^n) one ih
      intro r hr
      by_cases h:r≤2^n
      · exact ih r ⟨hr.1,h⟩
      · have cmp:=jump (2^n) one r ⟨le_of_not_ge h,(hr.2.trans_eq (by rw [pow_succ,mul_comm]))⟩
        linarith only [last,cmp]
  intro R rr
  obtain ⟨n,hn⟩:=((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually_ge_atTop R).exists
  exact improve R rr (fun r hr=>windows n r ⟨hr.1,hr.2.trans hn⟩)

/-- The sampled planes need not be continuous in the radius. The genuine
compact-ratio flattening estimate supplies the increment between consecutive
dyadic windows, so the improvement from finite physical rectangles propagates
to arbitrary radii. -/
theorem on_any_original_unmarked_surface_a_strict_tilt_improvement_on_each_tracked_finite_annulus_gives_one_reference_plane_on_the_entire_outward_tail
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){u:ℝ→E3}
    (U:SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) u)
    {ε:ℝ}(ep:0<ε):∃δ>0,∀a∈Ioo (0:ℝ) δ,∀m:E3,coreNormalDistance (u a) m≤ε →
      (∀R≥1,(∀r∈Icc (1:ℝ) R,coreNormalDistance (u (a/r)) m≤ε)→coreNormalDistance (u (a/R)) m≤ε/2) →
      ∀R≥1,coreNormalDistance (u (a/R)) m≤ε/2:=by
  obtain ⟨δ,dp,control⟩:=any_two_real_material_central_plane_normal_choices_are_uniformly_close_up_to_sign_across_every_compact_ratio_band_at_all_sufficiently_large_observation_scales s normal U U (lo:=1) (hi:=2) zero_lt_one (half_pos ep)
  refine ⟨δ,dp,?_⟩
  intro a ha m initial close
  apply extend_tilt_over_successive_doubled_radius_intervals (fun r=>coreNormalDistance (u (a/r)) m) (by simpa using initial) _ close
  intro b hb r hr
  have bpos:0<b:=zero_lt_one.trans_le hb
  have rpos:0<r:=bpos.trans_le hr.1
  have base:a/r∈Ioo (0:ℝ) δ:=⟨div_pos ha.1 rpos,(div_le_self ha.1.le (hb.trans hr.1)).trans_lt ha.2⟩
  have quot:(a/b)/(a/r)=r/b:=by field_simp [ha.1.ne']
  have size:(a/b)/(a/r)∈Icc (1:ℝ) 2:=by rw [quot];exact ⟨(le_div_iff₀ bpos).mpr (by simpa using hr.1),(div_le_iff₀ bpos).mpr hr.2⟩
  have same:=control (a/r) base (a/b) (div_pos ha.1 bpos) size
  have tilt:coreNormalDistance (u (a/r)) (u (a/b))≤ε/2:=(min_lt_iff.mpr same).le
  exact (the_chord_distance_between_unoriented_physical_plane_normals_obeys_the_triangle_inequality (u (a/r)) (u (a/b)) m).trans (by linarith only [tilt])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_any_original_unmarked_surface_a_strict_tilt_improvement_on_each_tracked_finite_annulus_gives_one_reference_plane_on_the_entire_outward_tail
