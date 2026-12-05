import TwoAxisHelicoid.PaperTheActualAngularHeightVelocityOnAnyUniformlyFlatteningFamilyOfTrueFiveTurnMinimalStripsGrowsAtMostLikeTheFourthRootWithExplicitIndividualInnerRadiusAndSlopeCharge
import TwoAxisHelicoid.PaperOneAndTheSameInfiniteOriginalFixedFrameSpiralHasSublinearOneTurnHeightGrowthAndThreeQuartersCartesianSlopeJumpDecayAtEveryRadiusWithoutAnyOuterCutoff
import TwoAxisHelicoid.PaperTheSingleCanonicalLogHeightOfAnActualInfiniteOriginalFixedPlaneSpiralIsAnalyticSolvesTheTrueMinimalGraphEquationAndRecoversItsCartesianSlopeFromTheMeasuredPhysicalNormalAtEveryInteriorParameter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Metric Topology
open scoped Topology ContDiff RealInnerProductSpace

theorem the_true_cartesian_slope_read_from_either_normal_pole_has_norm_at_most_twice_the_unoriented_normal_error
    {m n:E3}(un:‖m‖=1){δ:ℝ}(dp:0≤δ)(small:δ≤1/2)(tilt:‖n-m‖≤δ ∨ ‖n+m‖≤δ):
    ‖cartesianSlopeFromPhysicalNormal un n‖≤2*δ:=by
  obtain ⟨v,w⟩:=near_either_fixed_normal_pole_the_vertical_component_is_separated_from_zero_and_the_horizontal_component_is_small un tilt
  have lo:1/2≤|inner ℝ n m|:=by linarith only [v,small]
  have vp:0 < |inner ℝ n m|:=by linarith only [lo]
  rw [cartesianSlopeFromPhysicalNormal,norm_smul,Real.norm_eq_abs,abs_inv,abs_neg,←div_eq_inv_mul,div_le_iff₀ vp]
  nlinarith only [w,mul_le_mul_of_nonneg_left lo dp]

theorem on_each_actual_ordered_infinite_original_spiral_the_absolute_cartesian_slope_has_three_quarter_power_decay_and_the_canonical_angular_height_has_only_fourth_root_growth_on_all_five_retained_turns :
    ∃W>0,∀(s:PaperSurface){N:E3→E3},IsGeometricUnitNormalField s.image N →
    ∀{a B ε ζ S:ℝ},0<a→0≤B→0≤ε→ε≤1/16→0<ζ→∀{m:E3}(un:‖m‖=1)
      (F:C(Ici (1:ℝ) × Icc (0:ℝ) B,s.carrier)),
    let X:=coordinateToEuclidean ∘ s.position
    let Y:=fun p:s.carrier=>a • X p
    let H:=fun (r:Ici (1:ℝ))(y:Icc (0:ℝ) B)=>inner ℝ (Y (F (r,y))) m
    let k:=2*Real.pi
    let Z:=physicalSpiralLogPoint
    let h:=originalInfiniteSpiralLogHeight s F a m
    let p:=materialCartesianSlopeOfLogHeight h 1
    (∀r y,concentrationPlaneProjection un (Y (F (r,y)))=r.val • orientationRay (y.val:OrientationCircle) ∧
      (r.val≤S→|H r y|<ζ) ∧ (‖N (X (F (r,y)))-m‖≤2*ε ∨ ‖N (X (F (r,y)))+m‖≤2*ε)) →
    ((∀r y y',y'.val=y.val+1→H r y<H r y') ∨ (∀r y y',y'.val=y.val+1→H r y'<H r y)) →
    (∀τ>0,∃R:ℝ,∀r:Ici (1:ℝ),R<r.val→∀y:Icc (0:ℝ) B,‖N (X (F (r,y)))-m‖<τ ∨ ‖N (X (F (r,y)))+m‖<τ) →
    ∀x₀ θ₀:ℝ,W<x₀→Real.exp x₀≤S→W<θ₀-2*k→θ₀+3*k+W<k*B-k→ Complex.exp ((θ₀:ℂ)*I)=1 →
      ∃L>0,∀y≥0,∀t∈Icc (-2*k) (3*k),
        ‖p (Z (x₀+y) (θ₀+t))‖≤L*Real.exp (-(3/4)*y) ∧
        |fderiv ℝ h (Z (x₀+y) (θ₀+t)) I|≤L*Real.exp x₀*Real.exp (y/4):=by
  obtain ⟨W,wp,C,cp,est⟩:=for_one_genuine_infinite_original_fixed_frame_material_spiral_its_canonical_logarithmic_one_turn_height_and_cartesian_slope_jump_obey_the_same_fourth_root_and_three_quarters_estimates_to_infinity
  refine ⟨W,wp,?_⟩
  intro s N normal a B ε ζ S ap bnn ep small zp m un F X Y H k Z h p marks order remote x₀ θ₀ xp xS bot top phase
  let J:=Icc (-2*k) (3*k)
  let off:=Z x₀ θ₀
  let R:=Real.exp x₀
  let seam:=C*((2*ζ)/R)
  let D:=max 1 seam
  have kp:0<k:=by dsimp [k];positivity
  have rp:0<R:=Real.exp_pos _
  have sp:0≤ seam:=by dsimp [seam];positivity
  have dp:0<D:=lt_of_lt_of_le one_pos (le_max_left ..)
  have zx (x t:ℝ):(Z x t).re=x ∧ (Z x t).im=t:=by simp [Z,physicalSpiralLogPoint,Complex.equivRealProdCLM_symm_apply]
  have proj:Complex.exp off=(R:ℂ):=by
    change Complex.exp (physicalSpiralLogPoint x₀ θ₀)=_
    simp only [physicalSpiralLogPoint,Complex.equivRealProdCLM_symm_apply,Complex.exp_add,phase,mul_one,Complex.ofReal_exp,R]
  have sh (y t:ℝ):Z y t+off=Z (x₀+y) (θ₀+t):=by apply Complex.ext <;> simp [off,zx,add_comm]
  have law:=every_actual_infinite_original_fixed_frame_spiral_has_one_true_analytic_minimal_log_height_and_its_cartesian_slope_is_read_from_the_physical_normal_throughout_its_whole_open_halfstrip s normal ap bnn ep small un F (fun r y=>⟨(marks r y).1,(marks r y).2.2⟩)
  have inside (w:ℂ)(wr:0≤w.re)(wi:w.im∈J):w+off∈originalInfiniteSpiralLogDomain B:=by
    change 0<(w+off).re ∧ (w+off).im∈Ioo 0 (k*B)
    rw [Complex.add_re,Complex.add_im,show off.re=x₀ from (zx _ _).1,show off.im=θ₀ from (zx _ _).2]
    exact ⟨by linarith only [wr,wp,xp],by linarith only [wi.1,bot,wp],by linarith only [wi.2,top,kp,wp]⟩
  have data (j:Unit)(w:ℂ)(wr:0≤w.re)(wi:w.im∈J):
      ContDiffAt ℝ ∞ h (w+off) ∧ coordinateMeanCurvature (logarithmicGraph h) (w+off)=0 ∧ ‖p (w+off)‖≤1/3 ∧ ‖p (w+off)‖≤D:=by
    have v:=law _ (inside w wr wi)
    exact ⟨v.1.contDiffAt,v.2.2.1,v.2.2.2.1.trans (by linarith),v.2.2.2.1.trans ((show 4*ε≤1 by linarith).trans (le_max_left ..))⟩
  have flat (v:ℝ)(vp:0<v):∃T≥0,∀j:Unit,∀y≥T,∀t∈J,‖p (Z y t+off)‖≤v:=by
    let τ:=min (v/2) (1/2)
    have τp:0<τ:=lt_min (by positivity) (by norm_num)
    obtain ⟨r₀,far⟩:=remote τ τp
    obtain ⟨T,large⟩:=Filter.eventually_atTop.mp (Real.tendsto_exp_atTop.eventually_gt_atTop r₀)
    refine ⟨max 0 T,le_max_left ..,?_⟩
    intro j y cut t ht
    have yp:0≤y:=(le_max_left _ _).trans cut
    have inp:=inside (Z y t) (by rwa [(zx _ _).1]) (by rwa [(zx _ _).2])
    obtain ⟨r,u,rad,_,_,read⟩:=(law _ inp).2.2.2.2
    have re:(Z y t+off).re=x₀+y:=by rw [sh,(zx _ _).1]
    rw [re] at rad
    have fr:r₀<r.val:=rad ▸ large _ (by linarith only [(le_max_right 0 T).trans cut,xp,wp] : T≤x₀+y)
    have estimate:=the_true_cartesian_slope_read_from_either_normal_pole_has_norm_at_most_twice_the_unoriented_normal_error un τp.le (min_le_right ..) ((far _ fr u).imp le_of_lt le_of_lt)
    change p (Z y t+off)=_ at read
    rw [read]; exact estimate.trans (by dsimp [τ];linarith only [min_le_left (v/2) (1/2:ℝ)])
  have jump (j:Unit)(y:ℝ)(hy:0≤y)(t:ℝ)(ht:t∈Icc (-2*k) (2*k)):
      ‖p (Z y (t+k)+off)-p (Z y t+off)‖≤ seam*Real.exp (-(3/4)*y):=by
    have v:=(est s normal ap bnn ep small un F marks order x₀ (x₀+y) (θ₀+t) xp (by linarith) (by linarith only [bot,ht.1]) (by linarith only [top,ht.2,kp]) xS).2
    rw [sh,sh]
    have z1:Z (x₀+y) (θ₀+(t+k))=(⟨x₀+y,θ₀+t⟩:ℂ)+(2*Real.pi:ℝ) • I:=by apply Complex.ext <;> simp [zx,Complex.real_smul,k,add_assoc]
    have z2:Z (x₀+y) (θ₀+t)=(⟨x₀+y,θ₀+t⟩:ℂ):=by apply Complex.ext <;> simp [zx]
    simpa only [z1,z2,add_sub_cancel_left,seam,R] using v
  obtain ⟨L,lp,est'⟩:=uniform_subcritical_cartesian_slope_decay_for_all_uniformly_flattening_actual_minimal_five_turn_strips_relative_to_each_individual_slope_and_turn_seam_charge (fun _:Unit=>h) (fun _=>off) (fun _=>R) (fun _=>D) (fun _=>seam) (β:=3/4) (by norm_num) le_rfl (fun _=>rp) (fun _=>proj) (fun _=>dp) (fun _=>sp) (fun _=>le_max_right ..) data flat jump
  refine ⟨L*D,mul_pos lp dp,?_⟩
  intro y yp t ht
  have cut:=est' () y yp t ht
  change ‖p (Z y t+off)‖≤L*D*Real.exp (-(3/4*y)) at cut
  rw [sh] at cut
  have e:=the_true_physical_angular_height_speed_never_exceeds_the_horizontal_radius_times_the_cartesian_slope (((law _ (inside (Z y t) (by rwa [(zx _ _).1]) (by rwa [(zx _ _).2]))).1.differentiableAt))
  rw [sh] at e
  refine ⟨by simpa only [neg_mul] using cut,e.trans ((mul_le_mul_of_nonneg_left cut (Real.exp_pos _).le).trans_eq ?_)⟩
  rw [(zx _ _).1,Real.exp_add]
  calc
    _=L*D*Real.exp x₀*(Real.exp y*Real.exp (-(3/4*y))):=by ring
    _=L*D*Real.exp x₀*Real.exp (y/4):=by rw [←Real.exp_add];congr 2;ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_each_actual_ordered_infinite_original_spiral_the_absolute_cartesian_slope_has_three_quarter_power_decay_and_the_canonical_angular_height_has_only_fourth_root_growth_on_all_five_retained_turns
