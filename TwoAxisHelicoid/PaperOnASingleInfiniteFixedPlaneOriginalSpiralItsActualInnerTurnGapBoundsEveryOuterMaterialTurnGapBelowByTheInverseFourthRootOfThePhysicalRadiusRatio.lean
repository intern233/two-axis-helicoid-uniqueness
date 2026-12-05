import TwoAxisHelicoid.PaperOnEveryLongMiddleBandOfOneStrictlyOrderedShallowMinimalLogarithmicGraphItsActualTurnGapAtEitherEndOfTheSameRayControlsTheOtherByTheFourthRootOfTheRatio
import TwoAxisHelicoid.PaperOneAndTheSameInfiniteOriginalFixedFrameSpiralHasSublinearOneTurnHeightGrowthAndThreeQuartersCartesianSlopeJumpDecayAtEveryRadiusWithoutAnyOuterCutoff
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace ContDiff

theorem the_actual_positive_height_separation_of_a_single_infinite_fixed_frame_original_spiral_propagates_outward_with_a_two_sided_fourth_root_harnack_bound_and_no_outer_collar :
    ∃W>0,∀(s:PaperSurface){N:E3→E3},IsGeometricUnitNormalField s.image N →
    ∀{a B ε:ℝ},0<a→0≤B→0≤ε→ε≤1/16→∀{m:E3}(mu:‖m‖=1)
      (F:C(Ici (1:ℝ) × Icc (0:ℝ) B,s.carrier)),
    let X:=coordinateToEuclidean ∘ s.position
    let Y:=fun p:s.carrier=>a • X p
    let H:=fun (r:Ici (1:ℝ))(y:Icc (0:ℝ) B)=>inner ℝ (Y (F (r,y))) m
    let k:=2*Real.pi
    let b:=k • I
    let h:=originalInfiniteSpiralLogHeight s F a m
    (∀r y,concentrationPlaneProjection mu (Y (F (r,y)))=r.val • orientationRay (y.val:OrientationCircle) ∧
      (‖N (X (F (r,y)))-m‖≤2*ε ∨ ‖N (X (F (r,y)))+m‖≤2*ε)) →
    ((∀r y y',y'.val=y.val+1→H r y<H r y') ∨ (∀r y y',y'.val=y.val+1→H r y'<H r y)) →
    ∀x₀ x θ:ℝ,W<x₀→x₀≤x→W<θ→θ+W<k*B-k →
      let z:ℂ:=⟨x,θ⟩
      let q:ℂ:=⟨x₀,θ⟩
      let M:=minimalGraphSeparationHarnackConstant^2*Real.exp ((x-x₀)/4)
      0 < |h (q+b)-h q| ∧ |h (z+b)-h z|≤M*|h (q+b)-h q| ∧ |h (q+b)-h q|≤M*|h (z+b)-h z|:=by
  obtain ⟨W,wp,compare⟩:=the_true_one_turn_separation_of_a_single_ordered_shallow_logarithmic_graph_on_a_middle_ray_satisfies_the_fourth_root_harnack_bound_in_both_directions_independently_of_the_radial_length
  refine ⟨W,wp,?_⟩
  intro s N normal a B ε ap bp ep es m mu F X Y H k b h marks order x₀ x θ low inc bot top z q M
  let R:=Real.exp (x+W+1)
  have RRpos:0<R:=Real.exp_pos _
  have r1:1≤R:=Real.one_le_exp_iff.mpr (by linarith)
  have lr:Real.log R=x+W+1:=Real.log_exp _
  have high:x+W<Real.log R:=by rw [lr];linarith
  let f:=originalInfiniteSpiralTruncation F R
  let toRad(r:Icc (1:ℝ) R):Ici (1:ℝ):=⟨r.val,r.property.1⟩
  let h':=originalFixedFrameLogHeight s f a m
  let Ω:=originalFixedFrameLogDomain R B
  let A:=k*B-k
  have RR:0<R:=RRpos
  have kp:0<k:=by dsimp [k];positivity
  have kk:A+k=k*B:=by dsimp [A];ring
  have br:b.re=0:=by simp [b]
  have bi:b.im=k:=by simp [b]
  have fields:=every_true_fixed_frame_original_material_rectangle_has_one_normalized_dominant_horizontal_coordinate_with_the_true_log_minimal_height_and_holomorphic_gauss_field s normal ap r1 bp ep es mu f (fun r y=>(marks (toRad r) y).1) (fun r y=>(marks (toRad r) y).2) 0 0
  obtain ⟨_,_,all⟩:=fields
  have curvature:=the_canonical_logarithmic_height_of_a_true_fixed_frame_original_material_rectangle_has_zero_actual_spatial_mean_curvature_at_each_interior_parameter s normal ap r1 bp ep (by linarith) mu f (fun r y=>(marks (toRad r) y).1) (fun r y=>(marks (toRad r) y).2)
  have geom(w:ℂ)(hw:w∈originalPolarLogBox (Real.log R) (A+k)):
      ContDiffAt ℝ ∞ h' w ∧ coordinateMeanCurvature (logarithmicGraph h') w=0 ∧ SublinearSepLogMinimal h' w ∧ sublinearSepGradSq h' w≤Real.exp (2*w.re)/4:=by
    rw [kk] at hw
    have ww:w∈Ω:=hw
    obtain ⟨an,mg,size,_⟩:=all w ww
    refine ⟨an.contDiffAt,curvature w ww,mg,?_⟩
    have re:Real.exp (2*w.re)=(Real.exp w.re)^2:=by rw [two_mul,Real.exp_add,pow_two]
    have paid:sublinearSepGradSq h' w≤(4*ε)^2*(Real.exp w.re)^2:=(div_le_iff₀ (sq_pos_of_pos (Real.exp_pos _))).mp size
    have sq:(4*ε)^2≤(1/2:ℝ)^2:=(sq_le_sq₀ (by positivity) (by norm_num)).mpr (by linarith)
    rw [re]
    nlinarith only [paid,mul_le_mul_of_nonneg_right sq (sq_nonneg (Real.exp w.re))]
  have ordered:=originalFixedFrameLogHeight_preserves_the_exact_strict_adjacent_material_turn_order_of_the_entire_underlying_original_rectangle s RR f a m (order.imp (fun up r=>up (toRad r)) (fun down r=>down (toRad r)))

  have box(w:ℂ)(hw:w∈originalPolarLogBox (Real.log R) (A+b.im)):
      ContDiffAt ℝ 2 h' w ∧ SublinearSepLogMinimal h' w ∧ fderiv ℝ h' w 1 ^ 2+fderiv ℝ h' w I ^ 2≤Real.exp (2*w.re)/4:=by
    rw [bi] at hw
    obtain ⟨smooth,_,pde,est⟩:=geom w hw
    exact ⟨smooth.of_le (by simp),pde,est⟩
  have both:=compare h' (Real.log R) A b br (bi ▸ kp.le) box ordered x₀ x θ low inc high bot top
  have qsmall:q∈originalPolarLogBox (Real.log R) A:=⟨⟨wp.trans low,by change x₀<Real.log R;linarith⟩,wp.trans bot,by change θ<k*B-k;linarith only [top,wp]⟩
  have non:0 < |h' (q+b)-h' q|:=abs_pos.mpr (sub_ne_zero.mpr (ordered.elim (fun up=>(up q qsmall).ne') (fun down=>(down q qsmall).ne)))
  have eq(y:ℝ)(lo:W<y)(hi:y≤x):
      h (⟨y,θ⟩+b)=h' (⟨y,θ⟩+b) ∧ h ⟨y,θ⟩=h' ⟨y,θ⟩:=by
    let w:ℂ:=⟨y,θ⟩
    have one:w∈Ω:=⟨⟨wp.trans lo,by change y<Real.log R;linarith⟩,wp.trans bot,by change θ<k*B;linarith only [top,kp,wp]⟩
    have two:w+b∈Ω:=by
      change (w+b).re∈Ioo 0 (Real.log R) ∧ (w+b).im∈Ioo 0 (k*B)
      rw [add_re,br,add_zero,add_im,bi]
      exact ⟨one.1,by change 0<θ+k;linarith only [bot,kp,wp],by change θ+k<k*B;linarith only [top,wp]⟩
    exact ⟨originalInfiniteSpiralLogHeight_eq_on_every_closed_truncation s F a m (originalFixedFrameLogDomain_subset_closed RR two),originalInfiniteSpiralLogHeight_eq_on_every_closed_truncation s F a m (originalFixedFrameLogDomain_subset_closed RR one)⟩
  dsimp only [z,q,M]
  rw [(eq x₀ low inc).1,(eq x₀ low inc).2,(eq x (low.trans_le inc) le_rfl).1,(eq x (low.trans_le inc) le_rfl).2]
  exact ⟨non,both⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_positive_height_separation_of_a_single_infinite_fixed_frame_original_spiral_propagates_outward_with_a_two_sided_fourth_root_harnack_bound_and_no_outer_collar
