import TwoAxisHelicoid.PaperAnActualOriginalFixedFrameSpiralsStrictMaterialTurnOrderAndItsArbitrarilyThinInnerWindowTransferExactlyToItsCanonicalPositiveRadianLogarithmicHeight
import TwoAxisHelicoid.PaperOnEveryActualFiniteFixedFrameOriginalMaterialSpiralTheCanonicalHeightIsAnalyticLogMinimalAndTheSingleNormalizedDominantHorizontalCoordinateHasItsTrueHolomorphicGaussMapAndExactDifferential
import TwoAxisHelicoid.PaperTheCanonicalPhysicalLogarithmicGraphOfEveryActualFixedFrameOriginalMaterialSpiralHasPointwiseZeroSpatialMeanCurvatureThroughoutItsWholeOpenRectangle

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace ContDiff

/-- The two radial bounds apply to the canonical log height of one true
original embedded rectangle. Both the inner amplitude and the radius used
to normalize its true Cartesian slope are measured on this same surface. -/
theorem on_the_actual_fixed_frame_original_material_rectangle_the_canonical_one_turn_gap_and_cartesian_slope_jump_obey_fourth_root_growth_and_three_quarters_decay_from_its_arbitrarily_thin_inner_window :
    ∃W>0,∃C>0,∀(s:PaperSurface){N:E3→E3},IsGeometricUnitNormalField s.image N →
    ∀{a R B ε ζ S:ℝ},0<a→1≤R→0≤B→0≤ε→ε≤1/16→∀{m:E3}(mu:‖m‖=1)
      (F:C(Icc (1:ℝ) R × Icc (0:ℝ) B,s.carrier)),
    let X:=coordinateToEuclidean ∘ s.position
    let Y:=fun p:s.carrier=>a • X p
    let H:=fun (r:Icc (1:ℝ) R)(y:Icc (0:ℝ) B)=>inner ℝ (Y (F (r,y))) m
    let k:=2*Real.pi
    let b:=k • I
    let h:=originalFixedFrameLogHeight s F a m
    let p:=materialCartesianSlopeOfLogHeight h 1
    (∀r y,concentrationPlaneProjection mu (Y (F (r,y)))=r.val • orientationRay (y.val:OrientationCircle) ∧
      (r.val≤S→|H r y|<ζ) ∧ (‖N (X (F (r,y)))-m‖≤2*ε ∨ ‖N (X (F (r,y)))+m‖≤2*ε)) →
    ((∀r y y',y'.val=y.val+1→H r y<H r y') ∨ (∀r y y',y'.val=y.val+1→H r y'<H r y)) →
    ∀x₀ x θ:ℝ,W<x₀→x₀≤x→x+W<Real.log R→W<θ→θ+W<k*B-k→Real.exp x₀≤S →
      let z:ℂ:=⟨x,θ⟩
      |h (z+b)-h z| ≤ minimalGraphSeparationHarnackConstant^2*Real.exp ((x-x₀)/4)*(2*ζ) ∧
        ‖p (z+b)-p z‖≤C*((2*ζ)/Real.exp x₀)*Real.exp (-(3/4)*(x-x₀)):=by
  obtain ⟨W,wp,C,cp,transport⟩:=across_the_middle_of_each_ordered_shallow_minimal_logarithmic_rectangle_the_true_one_turn_cartesian_slope_jump_decays_at_the_three_quarters_radial_power_relative_to_the_inner_gap
  refine ⟨W,wp,C,cp,?_⟩
  intro s N normal a R B ε ζ S ap rp bp ep es m mu F X Y H k b h p marks order x₀ x θ low inc high bot top inner z
  let Ω:=originalFixedFrameLogDomain R B
  let A:=k*B-k
  have RR:0<R:=zero_lt_one.trans_le rp
  have kp:0<k:=by dsimp [k];positivity
  have kk:A+k=k*B:=by dsimp [A];ring
  have period:Complex.exp ((k:ℂ)*I)=1:=by simp [k]
  have br:b.re=0:=by simp [b]
  have bi:b.im=k:=by simp [b]
  have fields:=every_true_fixed_frame_original_material_rectangle_has_one_normalized_dominant_horizontal_coordinate_with_the_true_log_minimal_height_and_holomorphic_gauss_field s normal ap rp bp ep es mu F (fun r y=>(marks r y).1) (fun r y=>(marks r y).2.2) 0 0
  obtain ⟨_,_,all⟩:=fields
  have curvature:=the_canonical_logarithmic_height_of_a_true_fixed_frame_original_material_rectangle_has_zero_actual_spatial_mean_curvature_at_each_interior_parameter s normal ap rp bp ep (by linarith) mu F (fun r y=>(marks r y).1) (fun r y=>(marks r y).2.2)
  have geom(w:ℂ)(hw:w∈originalPolarLogBox (Real.log R) (A+k)):
      ContDiffAt ℝ ∞ h w ∧ coordinateMeanCurvature (logarithmicGraph h) w=0 ∧ SublinearSepLogMinimal h w ∧ sublinearSepGradSq h w≤Real.exp (2*w.re)/4:=by
    rw [kk] at hw
    have ww:w∈Ω:=hw
    obtain ⟨an,mg,size,_⟩:=all w ww
    refine ⟨an.contDiffAt,curvature w ww,mg,?_⟩
    have re:Real.exp (2*w.re)=(Real.exp w.re)^2:=by rw [two_mul,Real.exp_add,pow_two]
    have paid:sublinearSepGradSq h w≤(4*ε)^2*(Real.exp w.re)^2:=(div_le_iff₀ (sq_pos_of_pos (Real.exp_pos _))).mp size
    have sq:(4*ε)^2≤(1/2:ℝ)^2:=(sq_le_sq₀ (by positivity) (by norm_num)).mpr (by linarith)
    rw [re]
    nlinarith only [paid,mul_le_mul_of_nonneg_right sq (sq_nonneg (Real.exp w.re))]
  have ordered:=originalFixedFrameLogHeight_preserves_the_exact_strict_adjacent_material_turn_order_of_the_entire_underlying_original_rectangle s RR F a m order
  let q:ℂ:=⟨x₀,θ⟩
  have gq:q∈Ω:=⟨⟨wp.trans low,by change x₀<Real.log R;linarith⟩,wp.trans bot,by change θ<k*B;linarith⟩
  have gnext:q+b∈Ω:=by
    change (q+b).re∈Ioo 0 (Real.log R) ∧ (q+b).im∈Ioo 0 (k*B)
    rw [add_re,br,add_zero,add_im,bi]
    exact ⟨gq.1,by change 0<θ+k;linarith,by change θ+k<k*B;linarith⟩
  have innerCost:=a_true_original_rectangle_thin_on_its_initial_material_annulus_has_canonical_logarithmic_height_gap_bounded_by_twice_that_thickness_at_every_closed_turn_in_the_window s F a m (fun r y=>(marks r y).2.1) br (originalFixedFrameLogDomain_subset_closed RR gq) (originalFixedFrameLogDomain_subset_closed RR gnext) inner
  obtain ⟨gap,slope⟩:=transport h (Real.log R) A k kp.le period geom ordered x₀ x θ low inc high bot top
  apply And.intro (gap.trans (mul_le_mul_of_nonneg_left innerCost.le (by positivity)))
  exact slope.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right innerCost.le (Real.exp_pos x₀).le) cp.le) (Real.exp_pos _).le)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_the_actual_fixed_frame_original_material_rectangle_the_canonical_one_turn_gap_and_cartesian_slope_jump_obey_fourth_root_growth_and_three_quarters_decay_from_its_arbitrarily_thin_inner_window
