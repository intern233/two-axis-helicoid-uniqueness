import TwoAxisHelicoid.PaperTheActualCartesianSlopeJumpAcrossOneFullAngularTurnOfAnyOrderedSmallSlopePhysicalMinimalLogGraphIsBoundedByItsAbsolutePhysicalHeightGapDividedByTheActualRadius

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff

/-- Bounds at a common angle, with one fixed angular and logarithmic radial
margin. The initial separation is the difference of the actual two heights;
no estimate on the derivative of either initial sheet is assumed. -/
theorem across_the_middle_of_each_ordered_shallow_minimal_logarithmic_rectangle_the_true_one_turn_cartesian_slope_jump_decays_at_the_three_quarters_radial_power_relative_to_the_inner_gap :
    ∃W>0,∃C>0,∀(h:ℂ→ℝ)(L A k:ℝ),0≤k → Complex.exp ((k:ℂ)*I)=1 →
    let b:= k • I
    let V:=originalPolarLogBox L (A+k)
    let U:=originalPolarLogBox L A
    let p:=materialCartesianSlopeOfLogHeight h 1
    (∀z∈V,ContDiffAt ℝ ∞ h z ∧ coordinateMeanCurvature (logarithmicGraph h) z=0 ∧
      SublinearSepLogMinimal h z ∧ sublinearSepGradSq h z≤Real.exp (2*z.re)/4) →
    ((∀z∈U,h z<h (z+b)) ∨ (∀z∈U,h (z+b)<h z)) →
    ∀x₀ x θ:ℝ,W<x₀→x₀≤x→x+W<L→W<θ→θ+W<A →
      let z:ℂ:=⟨x,θ⟩
      let q:ℂ:=⟨x₀,θ⟩
      |h (z+b)-h z| ≤ minimalGraphSeparationHarnackConstant^2*Real.exp ((x-x₀)/4)*|h (q+b)-h q| ∧
        ‖p (z+b)-p z‖≤C*(|h (q+b)-h q|/Real.exp x₀)*Real.exp (-(3/4)*(x-x₀)):=by
  obtain ⟨W,wp,fourth⟩:=one_turn_separation_of_a_true_ordered_shallow_logarithmic_height_in_any_long_radial_rectangle_grows_by_at_most_a_universal_constant_times_the_fourth_root_of_the_radial_ratio_on_its_entire_middle_angular_band
  let D:=minimalGraphSeparationHarnackConstant^2
  let C:=2*sublinearSepSheetGradientConstant*D
  have dp:0<D:=sq_pos_of_pos (zero_lt_one.trans_le sector_harnack_constant_one_le)
  have cons:=sublinearSepSheetGradientConstant_pos
  have cp:0<C:=by dsimp [C];positivity
  refine ⟨max W 2,wp.trans_le (le_max_left _ _),C,cp,?_⟩
  intro h L A k kp period b V U p fields order x₀ x θ xlo rise xhi ylo yhi z q
  have br:b.re=0:=by simp [b]
  have bi:b.im=k:=by simp [b]
  have low:W<x₀:=(le_max_left _ _).trans_lt xlo
  have bottom:W<θ:=(le_max_left _ _).trans_lt ylo
  have high:x+W<L:=lt_of_le_of_lt (by linarith only [le_max_left W (2:ℝ)]) xhi
  have top:θ+W<A:=lt_of_le_of_lt (by linarith only [le_max_left W (2:ℝ)]) yhi
  have grow:=fourth h L A b br (bi ▸ kp) (by
    intro w hw
    rw [bi] at hw
    obtain ⟨sm,_,minim,slope⟩:=fields w hw
    exact ⟨sm.of_le (by norm_num),minim,slope⟩) order x₀ x θ low rise high bottom top
  refine ⟨grow,?_⟩
  have middle(w:ℂ)(ww:w∈ball z 1):w∈U ∧ w∈V ∧ w+b∈V:=by
    have bound:‖w-z‖<1:=mem_ball_iff_norm.mp ww
    have re:=abs_lt.mp ((abs_re_le_norm (w-z)).trans_lt bound)
    have im:=abs_lt.mp ((abs_im_le_norm (w-z)).trans_lt bound)
    change -1<w.re-x ∧ w.re-x<1 at re
    change -1<w.im-θ ∧ w.im-θ<1 at im
    have x0:0<w.re:=by linarith only [le_max_right W (2:ℝ),xlo,rise,re.1]
    have xR:w.re<L:=by linarith only [le_max_right W (2:ℝ),xhi,re.2]
    have y0:0<w.im:=by linarith only [le_max_right W (2:ℝ),ylo,im.1]
    have yA:w.im<A:=by linarith only [le_max_right W (2:ℝ),yhi,im.2]
    refine ⟨⟨⟨x0,xR⟩,y0,yA⟩,⟨⟨x0,xR⟩,y0,by linarith⟩,?_⟩
    change (w+b).re∈Ioo 0 L ∧ (w+b).im∈Ioo 0 (A+k)
    rw [add_re,add_im,br,bi,add_zero];exact ⟨⟨x0,xR⟩,by linarith,by linarith⟩
  have one:=the_cartesian_slope_jump_across_one_full_turn_of_an_actually_ordered_shallow_minimal_logarithmic_graph_is_controlled_by_the_absolute_true_gap_divided_by_its_exponential_radius h k period z (by
    intro w ww v vv
    have inside:v∈V:=by
      rcases Set.mem_insert_iff.mp vv with eq|eq
      · exact eq ▸ (middle w ww).2.1
      · exact (Set.mem_singleton_iff.mp eq) ▸ (middle w ww).2.2
    obtain ⟨sm,mg,_,slope⟩:=fields v inside
    exact ⟨sm,mg,slope⟩) (order.imp (fun up w ww=>up w (middle w ww).1) (fun down w ww=>down w (middle w ww).1))
  let g:=|h (q+b)-h q|
  let gap:=|h (z+b)-h z|
  change gap≤D*Real.exp ((x-x₀)/4)*g at grow
  change ‖p (z+b)-p z‖≤2*sublinearSepSheetGradientConstant*gap/Real.exp x at one
  apply one.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left grow (show 0≤2*sublinearSepSheetGradientConstant by positivity)) (Real.exp_pos x).le).trans_eq ?_)
  have ex:Real.exp x=Real.exp x₀*Real.exp (x-x₀):=by rw [←Real.exp_add];congr 1;ring
  have decay:Real.exp (-(3/4)*(x-x₀))=Real.exp ((x-x₀)/4)/Real.exp (x-x₀):=by rw [←Real.exp_sub];congr 1;ring
  rw [ex,decay]
  dsimp only [C,g];ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.across_the_middle_of_each_ordered_shallow_minimal_logarithmic_rectangle_the_true_one_turn_cartesian_slope_jump_decays_at_the_three_quarters_radial_power_relative_to_the_inner_gap
