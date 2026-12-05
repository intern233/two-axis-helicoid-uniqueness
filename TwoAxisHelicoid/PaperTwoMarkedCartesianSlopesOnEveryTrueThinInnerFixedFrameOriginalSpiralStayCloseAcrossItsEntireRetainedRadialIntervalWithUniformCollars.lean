import TwoAxisHelicoid.PaperTheActualCartesianSlopesAtTwoMarkedOriginalMaterialRadiiOnATrackedFixedFrameSpiralDifferByTheTwoCircleOscillationsItsTrueSeamJumpAndACubicFixedFrameError
import TwoAxisHelicoid.PaperTheActualCanonicalHeightGapAndTrueCartesianSlopeJumpOfTheGenuineFixedFrameOriginalSpiralObeyUniformFourthRootAndThreeQuartersRadialBoundsFromItsArbitrarilyThinPhysicalInnerAnnulus
import TwoAxisHelicoid.PaperTheActualFixedFrameOrderedOriginalSpiralCanBeChosenArbitrarilyThinOnAnyPrescribedInitialRadialWindowAndKeepsThatSameMaterialOnEveryAdmissibleFartherContinuation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped Topology RealInnerProductSpace ContDiff

/-- The inner and outer logarithmic collars have the same universal width.
Neither separation decay nor the Gauss moment is assumed for the material
rectangle.  The actual measured circle oscillation enters only at the ends. -/
theorem the_true_material_cartesian_slopes_at_each_retained_radius_of_every_ordered_fixed_frame_spiral_differ_from_the_slope_of_one_fixed_inner_mark_by_its_thin_inner_window_cost_its_true_circle_oscillation_and_a_cubic_error :
    ∃A>0,∃θ>0,∃B≥1,∃C>0,∀(s:PaperSurface){N:E3→E3},IsGeometricUnitNormalField s.image N →
    ∀{a R ε ζ δ:ℝ},0<a→1≤R→0≤ε→ε≤1/64→0≤ζ→0≤δ→
    ∀{m:E3}(mu:‖m‖=1)(F:C(Icc (1:ℝ) R × Icc (0:ℝ) B,s.carrier)),
    let X:=coordinateToEuclidean ∘ s.position
    let Y:=fun q:s.carrier=>a • X q
    let H:=fun (r:Icc (1:ℝ) R)(y:Icc (0:ℝ) B)=>inner ℝ (Y (F (r,y))) m
    let h:=originalFixedFrameLogHeight s F a m
    let p:=materialCartesianSlopeOfLogHeight h 1
    let Ω:=originalFixedFrameLogDomain R B
    (∀r y,concentrationPlaneProjection mu (Y (F (r,y)))=r.val • orientationRay (y.val:OrientationCircle) ∧
      (r.val≤Real.exp A→|H r y|<ζ) ∧ (‖N (X (F (r,y)))-m‖≤2*ε ∨ ‖N (X (F (r,y)))+m‖≤2*ε)) →
    ((∀r y y',y'.val=y.val+1→H r y<H r y') ∨ (∀r y y',y'.val=y.val+1→H r y'<H r y)) →
    (∀z∈Ω,∀w∈Ω,z.re=w.re→‖p z-p w‖≤δ) →
    ∀x:ℝ,A≤x→x+A≤Real.log R→
      (⟨A,θ⟩:ℂ)∈Ω ∧ (⟨x,θ⟩:ℂ)∈Ω ∧
      ‖p ⟨A,θ⟩-p ⟨x,θ⟩‖≤6000*(C*(2*ζ/Real.exp A)+δ+(4*ε)^3):=by
  obtain ⟨W,wp,C,cp,decay⟩:=on_the_actual_fixed_frame_original_material_rectangle_the_canonical_one_turn_gap_and_cartesian_slope_jump_obey_fourth_root_growth_and_three_quarters_decay_from_its_arbitrarily_thin_inner_window
  let A:=W+1
  let k:=2*Real.pi
  have kp:0<k:=by dsimp [k];positivity
  obtain ⟨j,large⟩:=exists_nat_gt (W/k)
  let θ:ℝ:=j*k
  have angle:W<θ:=(div_lt_iff₀ kp).mp large
  have ap:0<A:=by dsimp [A];linarith
  have posθ:0<θ:=wp.trans angle
  let B:=2+(θ+W+1)/k
  have eqB:k*B=2*k+(θ+W+1):=by dsimp [B];field_simp
  have bp:1≤B:=by dsimp [B];have :=div_nonneg (show 0≤θ+W+1 by linarith) kp.le;linarith
  refine ⟨A,ap,θ,posθ,B,bp,C,cp,?_⟩
  intro s N normal a R ε ζ δ sa ra ep es zp dp m mu F X Y H h p Ω data order circle x lo hi
  let z₀:ℂ:=⟨A,θ⟩
  let Z:=physicalSpiralLogPoint
  let T:=x-A
  have zadd(v t:ℝ):Z v t+z₀=(⟨v+A,t+θ⟩:ℂ):=rfl
  have turneq(v:ℝ):Z v k+z₀=(Z v 0+z₀)+k • I:=by apply Complex.ext <;> simp [zadd,Complex.real_smul];ring
  have scale:exp z₀=((Real.exp A:ℝ):ℂ):=by
    have eq:z₀=(A:ℂ)+(j:ℂ)*(2*Real.pi*I):=by apply Complex.ext <;> simp [z₀,θ,k,Complex.mul_im,Complex.mul_re]
    rw [eq,exp_add,exp_nat_mul,exp_two_pi_mul_I,one_pow,mul_one,Complex.ofReal_exp]
  have tp:0≤T:=sub_nonneg.mpr lo
  have box(v:ℝ)(hv:v∈Icc (0:ℝ) T)(t:ℝ)(ht:t∈Icc (0:ℝ) k):Z v t+z₀∈Ω:=by
    rw [zadd]
    change (0<v+A ∧ v+A<Real.log R) ∧ 0<t+θ ∧ t+θ<k*B
    rw [eqB]
    dsimp only [T] at hv
    exact ⟨⟨by linarith [hv.1],by linarith [hv.2]⟩,by linarith [ht.1],by linarith [ht.2]⟩
  have v₀:0∈Icc (0:ℝ) T:=⟨le_rfl,tp⟩
  have v₁:T∈Icc (0:ℝ) T:=⟨tp,le_rfl⟩
  have t₀:0∈Icc (0:ℝ) k:=⟨le_rfl,kp.le⟩
  have start:Z 0 0+z₀=(⟨A,θ⟩:ℂ):=by rw [zadd,zero_add,zero_add]
  have finish:Z T 0+z₀=(⟨x,θ⟩:ℂ):=by rw [zadd,zero_add,sub_add_cancel]
  refine ⟨start ▸ box 0 v₀ 0 t₀,finish ▸ box T v₁ 0 t₀,?_⟩
  let S:=C*(2*ζ/Real.exp A)
  have sg:0≤S:=by dsimp [S];positivity
  have actual:=on_any_interior_one_turn_band_of_a_true_original_fixed_frame_spiral_the_actual_marked_physical_cartesian_slopes_differ_by_a_uniform_multiple_of_the_two_circle_errors_the_seam_cost_and_the_cube_of_the_uniform_slope
    s normal sa ra (by linarith) ep es mu F (fun r y=>(data r y).1) (fun r y=>(data r y).2.2)
    z₀ (Real.exp_pos A) scale tp dp sg box (by
      intro t ht
      exact ⟨circle _ (box 0 v₀ t ht) _ (box 0 v₀ 0 t₀) rfl,circle _ (box T v₁ t ht) _ (box T v₁ 0 t₀) rfl⟩) (by
      intro v hv
      have mac:=decay s normal sa ra (by linarith) ep (by linarith) mu F data order A (v+A) θ
        (by dsimp [A];linarith) (by linarith [hv.1]) (by dsimp only [T] at hv;dsimp only [A] at hi;dsimp only [A];linarith [hv.2]) angle
        (by rw [eqB];linarith) le_rfl
      change ‖p (Z v k+z₀)-p (Z v 0+z₀)‖≤S*Real.exp (-(3/4)*v)
      rw [turneq,zadd,zero_add]
      simpa only [add_sub_cancel_right] using mac.2)
  change ‖p (Z 0 0+z₀)-p (Z T 0+z₀)‖≤_ at actual
  rwa [start,finish] at actual
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_material_cartesian_slopes_at_each_retained_radius_of_every_ordered_fixed_frame_spiral_differ_from_the_slope_of_one_fixed_inner_mark_by_its_thin_inner_window_cost_its_true_circle_oscillation_and_a_cubic_error
