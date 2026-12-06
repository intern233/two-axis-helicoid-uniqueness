import TwoAxisHelicoid.PaperTheFixedPhysicalHeightOnTheWholeClosedMiddleGaussLatitudeBandOfEveryUnmarkedOriginalSurfaceIsAProperMapAndControlsItsEuclideanRadiusLinearlyOutsideOneCompactCore
import TwoAxisHelicoid.PaperTheFixedSampledUnorientedPlaneOfAGenuineUnmarkedOriginalSurfaceIsIndependentOfTheChoiceOfActualGaussFieldAndEveryPossibleComplexHeightPoleIsAlongThatPlaneNormal
import TwoAxisHelicoid.PaperOnEveryGenuineConformallyFilledOriginalUnmarkedEmbeddedMinimalPuncturedTorusEveryNonzeroMeromorphicPhysicalHeightDifferentialInEveryActualOrientedChartHasExactlyADoublePole
import TwoAxisHelicoid.PaperAHeightDoublePoleOnAnyFilledUnmarkedOriginalSurfaceForcesPersistentlyPositiveCurvatureOnEveryExactStrictGaussLatitude
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace Manifold ContDiff

theorem a_fixed_strictly_positive_logarithmic_gauss_modulus_selects_one_signed_physical_normal_latitude_strictly_between_the_true_poles
    (c:ℝ)(cp:0<c):∃ν:ℝ,|ν|<1 ∧ ∀v:E3,‖v‖=1 → Real.log ‖stereoGauss v‖=c → v 2=ν:=by
  let A:=(Real.exp c)^2
  have ap:0<A:=sq_pos_of_pos (Real.exp_pos _)
  let ν:=(A-1)/(A+1)
  have den:0<A+1:=by linarith
  refine ⟨ν,abs_lt.mpr ⟨(lt_div_iff₀ den).mpr (by linarith),(div_lt_iff₀ den).mpr (by linarith)⟩,?_⟩
  intro v unit cond
  have off:v≠e3:=by
    intro eq
    have eq0:stereoGauss v=0:=by rw [eq];simp [stereoGauss,e3]
    rw [eq0,norm_zero,Real.log_zero] at cond;exact cp.ne' cond.symm
  have sq:=stereoGauss_norm_sq unit off
  change ‖stereoGauss v‖^2=(1+v 2)/(1-v 2) at sq
  have nz:‖stereoGauss v‖≠0:=by intro eq;rw [eq,Real.log_zero] at cond;exact cp.ne' cond.symm
  have val:‖stereoGauss v‖=Real.exp c:=by rw [←cond,Real.exp_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm nz))]
  have n2:1-v 2≠0:=by intro e;rw [e,div_zero,val] at sq;exact ap.ne' sq
  rw [val] at sq
  have law: A*(1-v 2)=1+v 2:=(eq_div_iff n2).mp sq
  apply (eq_div_iff den.ne').mpr
  nlinarith only [law]

/-- The vertical physical height grows at least linearly on each exact
strict latitude wherever that coordinate has a meromorphic pole. -/
theorem on_every_actual_end_where_a_complex_vertical_height_has_a_pole_its_absolute_real_height_grows_linearly_on_each_prescribed_strict_gauss_latitude
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    (E:PuncturedComplexEnd M)(H:ℂ→ℂ)(mer:MeromorphicAt H 0)(neg:meromorphicOrderAt H 0<0)
    (measure:∀ᶠ z in 𝓝[≠] (0:ℂ),(H z).re=(E.coord.symm z:E3) 2)
    (ν:ℝ)(strict:|ν|<1):
    ∃δ>0,∃R>0,∀p:M,R≤‖(p:E3)‖ → N (p:E3) 2=ν → δ*‖(p:E3)‖≤|(p:E3) 2|:=by
  obtain ⟨s,rfl⟩:=raw
  obtain ⟨u,pick⟩:=the_unmarked_original_has_a_single_choice_of_unoriented_plane_direction_at_each_scale_whose_physical_disks_are_sampled_to_all_orders_of_accuracy s normal
  obtain ⟨m,mu,_,fixed⟩:=every_geometrically_sampled_central_plane_choice_on_an_unmarked_original_surface_has_a_fixed_unoriented_limit_and_physically_samples_this_plane_at_all_scales s normal pick
  have parallel:=for_every_all_scale_sampled_normal_in_any_chosen_actual_gauss_field_every_meromorphic_height_primitive_on_an_unmarked_original_surface_has_parallel_physical_direction s normal mu fixed E e3 H mer neg (measure.mono fun z eq=>eq.trans (inner_e3 _).symm)
  let α:=inner ℝ e3 m
  have absone:|α|=1:=by
    have e:=congrArg norm parallel
    rw [norm_smul,mu,mul_one,Real.norm_eq_abs] at e
    have un:‖e3‖=1:=by apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp;rw [e3,norm_coord_sq];norm_num
    exact e.symm.trans un
  have vert(x:E3):|x 2|=|inner ℝ x m|:=by
    have calcDot:inner ℝ x e3=α*inner ℝ x m:=(congrArg (fun w:E3=>inner ℝ x w) parallel).trans (real_inner_smul_right _ _ _)
    rw [←inner_e3,calcDot,abs_mul,absone,one_mul]
  let j:s.carrier≃ₜs.image:=(surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isEmbedding.toHomeomorph
  obtain ⟨⟨δ,dp,R,rp,est⟩,_⟩:=on_each_unmarked_original_surface_the_fixed_physical_height_is_proper_on_every_closed_band_away_from_both_polar_gauss_directions_and_grows_at_least_linearly_in_the_physical_radius_there s rfl j (fun _=>rfl) normal mu fixed |ν| strict
  refine ⟨δ,dp,R,rp,?_⟩
  intro p far lat
  rw [vert]
  apply est p _ far
  change |inner ℝ m (N (p:E3))|≤|ν|
  rw [real_inner_comm (N (p:E3)) m,←vert,lat]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_fixed_strictly_positive_logarithmic_gauss_modulus_selects_one_signed_physical_normal_latitude_strictly_between_the_true_poles
#print axioms TwoAxisHelicoid.Paper.on_every_actual_end_where_a_complex_vertical_height_has_a_pole_its_absolute_real_height_grows_linearly_on_each_prescribed_strict_gauss_latitude
