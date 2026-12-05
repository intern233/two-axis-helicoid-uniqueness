import TwoAxisHelicoid.PaperAUniformlyShallowActualMaterialDiskAroundAUnitEquatorialSeedHasARadialMaterialArcGrowingTheSpatialRadiusByAFixedFactorWhilePayingOnlyItsSmallSlopeTimesTheProjectedStepInHeight
import TwoAxisHelicoid.PaperOnAnUnmarkedOriginalSurfaceEveryChoiceOfPhysicallySampledCentralPlaneNormalsVariesArbitrarilyLittleAcrossEveryUniformlyBoundedRatioOfSufficientlyLargeSpatialScales

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- Each actual step ends on the next *exact* sphere. Its new seed satisfies
the same angular inequality in the plane at the new observation scale, so
any number of steps may be concatenated without exhausting an angular margin. -/
theorem on_the_actual_unmarked_original_surface_every_far_equatorial_material_seed_admits_an_outward_continuation_to_the_next_exact_sphere_inside_the_strict_cone_of_the_new_moving_frame
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {u:ℝ→E3}(choice:SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) u) :
    let X:=coordinateToEuclidean ∘ s.position
    ∃d>0,d≤1/64 ∧ ∃δ>0,∀a∈Ioo (0:ℝ) δ,∀p:s.carrier,‖a • X p‖=1 →
      |inner ℝ (a • X p) (u a)|≤d/32 →
      let factor:=1+d/8
      let b:=a/factor
      ∃q:s.carrier,‖b • X q‖=1 ∧ |inner ℝ (b • X q) (u b)|≤d/32 ∧
        ∃γ:Path p q,∀t:unitInterval,dist (a • X (γ t)) (a • X p)<5*d := by
  intro X
  obtain ⟨d,dp,ds,disks⟩:=all_far_original_material_seeds_in_one_fixed_equatorial_cone_carry_true_continuous_graph_disks_of_one_fixed_relative_radius_with_arbitrarily_small_lipschitz_height s normal choice
  let h:=d/32
  have hp:0<h:=by dsimp [h];positivity
  let η:=h/32
  have ep:0<η:=by dsimp [η];positivity
  let k:=1+d/8
  have kp:0<k:=by dsimp [k];positivity
  have k1:1<k:=by dsimp [k];linarith
  have k2:k≤2:=by dsimp [k];linarith
  let θ:=h*d/32
  have tp:0<θ:=by dsimp [θ];positivity
  obtain ⟨δ,δp,graphs⟩:=disks η ep
  obtain ⟨e0,e0p,slow⟩:=any_two_real_material_central_plane_normal_choices_are_uniformly_close_up_to_sign_across_every_compact_ratio_band_at_all_sufficiently_large_observation_scales s normal choice choice (lo:=1/2) (hi:=1) (ε:=θ) (by norm_num) tp
  refine ⟨d,dp,ds,min δ e0,lt_min δp e0p,?_⟩
  intro a ab p onSphere low factor b
  have ap:0<a:=ab.1
  have bp:0<b:=div_pos ap kp
  have ratio:b/a=k⁻¹:=by dsimp [b,factor,k];field_simp
  have lower:1/2≤k⁻¹:=by rw [←one_div,le_div_iff₀ kp];linarith
  have upper:k⁻¹≤1:=by rw [←one_div,div_le_iff₀ kp];linarith
  have frame:=slow a ⟨ap,ab.2.trans_le (min_le_right _ _)⟩ b bp (ratio ▸ ⟨lower,upper⟩)
  let Y:=fun q:s.carrier=>a • X q
  let H:=fun z:E3=>inner ℝ z (u a)
  have initial:|H (Y p)|≤h:=low
  have diskData:=graphs a ⟨ap,ab.2.trans_le (min_le_left _ _)⟩ p onSphere (by change |H (Y p)|≤d;dsimp [h] at initial;linarith)
  obtain ⟨g,g0,stay,gain,_⟩:=the_outward_projected_radial_segment_of_a_genuine_small_slope_material_disk_has_quantitative_radial_gain_and_pointwise_small_height_cost Y p (choice.1 a) dp ds ep onSphere (by change |H (Y p)|≤d/16;dsimp [h] at initial;linarith) diskData
  have yc:Continuous Y:=(continuous_const (y:=a)).smul (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
  have start:‖Y (g 0)‖≤k:=by rw [g0,onSphere];exact k1.le
  have stop:k≤‖Y (g 1)‖:=by dsimp [k];linarith
  obtain ⟨t,hit⟩:=intermediate_value_univ (f:=fun t=>‖Y (g t)‖) 0 1 (yc.comp g.continuous).norm ⟨start,stop⟩
  let q:=g t
  have split:b • X q = k⁻¹ • Y q := by change (a/k) • X q=k⁻¹ • (a • X q);rw [smul_smul,div_eq_inv_mul]
  have qn:‖b • X q‖=1:=by rw [split,norm_smul,Real.norm_of_nonneg (inv_pos.mpr kp).le,show ‖Y q‖=k from hit,inv_mul_cancel₀ kp.ne']
  have ht:|H (Y q)|≤h+η*d:=by
    have tri:=abs_add_le (H (Y q)-H (Y p)) (H (Y p))
    rw [sub_add_cancel] at tri
    linarith only [tri,(stay t).2,initial]
  have base:|inner ℝ (b • X q) (u a)|≤(h+η*d)/k := by
    rw [split,real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr kp),div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ht (inv_pos.mpr kp).le
  have almost:|inner ℝ (b • X q) (u b)|≤|inner ℝ (b • X q) (u a)|+θ:=by
    rcases frame with minus|plus
    · have cs:=abs_real_inner_le_norm (b • X q) (u a-u b)
      rw [qn,one_mul,inner_sub_right,abs_sub_comm] at cs
      have tri:=abs_add_le (inner ℝ (b • X q) (u b)-inner ℝ (b • X q) (u a)) (inner ℝ (b • X q) (u a))
      rw [sub_add_cancel] at tri
      linarith
    · have cs:=abs_real_inner_le_norm (b • X q) (u a+u b)
      rw [qn,one_mul,inner_add_right] at cs
      have tri:=abs_add_le (inner ℝ (b • X q) (u a)+inner ℝ (b • X q) (u b)) (-(inner ℝ (b • X q) (u a)))
      rw [←sub_eq_add_neg,add_sub_cancel_left,abs_neg] at tri
      linarith
  have budget:(h+η*d)/k+θ≤h:=by
    apply (le_sub_iff_add_le.mp ?_)
    apply (div_le_iff₀ kp).2
    have cash:=mul_le_mul_of_nonneg_left k2 tp.le
    dsimp [k,θ,η] at cash ⊢
    nlinarith only [cash,mul_pos hp dp]
  refine ⟨q,qn,almost.trans ((add_le_add base (le_refl θ)).trans budget),?_⟩
  let γ:Path p q:=⟨⟨fun v:unitInterval=>g (v*t),g.continuous.comp (continuous_id.mul continuous_const)⟩,by simpa only [zero_mul] using g0,by simp only [one_mul,q]⟩
  exact ⟨γ,fun v=>(stay (v*t)).1⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_the_actual_unmarked_original_surface_every_far_equatorial_material_seed_admits_an_outward_continuation_to_the_next_exact_sphere_inside_the_strict_cone_of_the_new_moving_frame
