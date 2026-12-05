import TwoAxisHelicoid.PaperTwoMarkedCartesianSlopesOnEveryTrueThinInnerFixedFrameOriginalSpiralStayCloseAcrossItsEntireRetainedRadialIntervalWithUniformCollars
import TwoAxisHelicoid.PaperEveryPairOfActualLogarithmicCartesianSlopesOnATrackedOriginalMaterialRectangleBoundsTheDistanceOfTheTwoPhysicallySampledPlanesAtTheirTrueRadii
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped Topology RealInnerProductSpace ContDiff

/-- Uniform improvement on every tracked finite annulus of the actual
original unmarked surface.  Both collars have the same universal factor L.
The reference frame is selected before the outer radius is specified. -/
theorem on_every_original_unmarked_embedded_minimal_punctured_torus_a_physical_fixed_frame_tracks_all_finite_annuli_with_a_strict_eighth_tolerance_improvement_between_their_two_uniformly_trimmed_sampled_planes :
    ∃L>1,∀(s:PaperSurface){N:E3→E3},IsGeometricUnitNormalField s.image N →
    ∀{u:ℝ→E3},SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) u →
    ∃η>0,∀ε∈Ioc (0:ℝ) η,∃d>0,∀a∈Ioo (0:ℝ) d,∃m:E3,‖m‖=1 ∧ ‖m-u a‖<ε/4 ∧
      ∀R:ℝ,L^2≤R →
        (∀r∈Icc (1:ℝ) R,coreNormalDistance (u (a/r)) m≤ε) →
        coreNormalDistance (u (a/(R/L))) (u (a/L))≤ε/8:=by
  obtain ⟨A,ap,θ,_,B,bp,C,cp,moment⟩:=the_true_material_cartesian_slopes_at_each_retained_radius_of_every_ordered_fixed_frame_spiral_differ_from_the_slope_of_one_fixed_inner_mark_by_its_thin_inner_window_cost_its_true_circle_oscillation_and_a_cubic_error
  let L:=Real.exp A
  have lp:0<L:=Real.exp_pos _
  have large:1<L:=Real.one_lt_exp_iff.mpr ap
  refine ⟨L,large,?_⟩
  intro s N normal u choice
  obtain ⟨η₀,p₀,seed⟩:=a_fixed_frame_embedded_ordered_original_material_spiral_with_an_arbitrarily_thin_prescribed_inner_annulus_keeps_its_identical_inner_material_on_every_finite_tracked_outward_continuation s normal choice B bp
  obtain ⟨η₁,p₁,circle⟩:=on_every_actual_fixed_frame_original_material_rectangle_the_cartesian_slopes_of_its_canonical_log_height_on_each_true_angular_circle_are_uniformly_arbitrarily_close_independently_of_the_tracking_aperture s normal choice
  obtain ⟨η₂,p₂,sample⟩:=on_every_true_fixed_frame_original_rectangle_any_two_logarithmic_cartesian_slope_marks_control_the_distance_of_the_two_actually_sampled_planes_at_their_true_material_radii s normal choice
  let η:=min (min η₀ η₁) (min η₂ (1/100000))
  have pos:0<η:=lt_min (lt_min p₀ p₁) (lt_min p₂ (by norm_num))
  refine ⟨η,pos,?_⟩
  intro ε eb
  have ep:=eb.1
  have h₀:ε∈Ioc (0:ℝ) η₀:=⟨ep,eb.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have h₁:ε∈Ioc (0:ℝ) η₁:=⟨ep,eb.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have h₂:ε∈Ioc (0:ℝ) η₂:=⟨ep,eb.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have tiny:ε≤1/100000:=eb.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  let τ:=ε/10000000
  let ζ:=τ/(C+1)
  have τp:0<τ:=by dsimp [τ];positivity
  have sum:0<C+1:=by linarith
  have ζp:0<ζ:=div_pos τp sum
  have cost:C*(2*ζ/L)≤2*τ:=by
    have e:ζ*(C+1)=τ:=div_mul_cancel₀ _ sum.ne'
    calc C*(2*ζ/L)≤C*(2*ζ):=mul_le_mul_of_nonneg_left (div_le_self (by positivity) large.le) cp.le
         _≤_:=by nlinarith only [e,ζp]
  obtain ⟨d₀,d₀p,start⟩:=seed ε h₀ ζ ζp L large.le
  obtain ⟨d₁,d₁p,osc⟩:=circle ε h₁ τ τp
  obtain ⟨d₂,d₂p,compare⟩:=sample ε h₂ τ τp
  refine ⟨min d₀ (min d₁ d₂),lt_min d₀p (lt_min d₁p d₂p),?_⟩
  intro a ab
  have a₀:a∈Ioo (0:ℝ) d₀:=⟨ab.1,ab.2.trans_le (min_le_left _ _)⟩
  have a₁:a∈Ioo (0:ℝ) d₁:=⟨ab.1,ab.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have a₂:a∈Ioo (0:ℝ) d₂:=⟨ab.1,ab.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨m,mu,close,all⟩:=start a a₀
  refine ⟨m,mu,close.trans_le (min_le_right _ _),?_⟩
  intro R big tracked
  have Rbig:1<R:=lt_of_lt_of_le (by nlinarith only [large,sq_nonneg (L-1)] : 1<L^2) big
  have track:∀r∈Icc (1:ℝ) R,‖u (a/r)-m‖≤ε ∨ ‖u (a/r)+m‖≤ε:=fun r hr=>min_le_iff.mp (tracked r hr)
  obtain ⟨F,_,data,order⟩:=all R Rbig track
  let X:=coordinateToEuclidean ∘ s.position
  let h:=originalFixedFrameLogHeight s F a m
  let p:=materialCartesianSlopeOfLogHeight h 1
  have fields (r:Icc (1:ℝ) R)(t:Icc (0:ℝ) B):let v:=F (r,t)
      concentrationPlaneProjection mu (a • X v)=r.val • orientationRay (t.val:OrientationCircle) ∧
      |inner ℝ (a • X v) m|≤8*ε*r.val ∧ (‖N (X v)-m‖≤2*ε ∨ ‖N (X v)+m‖≤2*ε):=
    ⟨(data r t).1,(data r t).2.1,(data r t).2.2.2.2.2⟩
  let x:=Real.log (R/L)
  have pp:0<R/L:=div_pos (zero_lt_one.trans Rbig) lp
  have expx:Real.exp x=R/L:=Real.exp_log pp
  have inside:A≤x:=by
    apply Real.exp_le_exp.mp
    rw [expx]
    change L≤R/L
    apply (le_div_iff₀ lp).mpr;simpa [pow_two] using big
  have rim:x+A=Real.log R:=by
    dsimp [x,L]
    rw [Real.log_div (zero_lt_one.trans Rbig).ne' (Real.exp_pos _).ne',Real.log_exp,sub_add_cancel]
  have circles:=osc a a₁ m mu R Rbig.le B (zero_le_one.trans bp) track F fields
  obtain ⟨z₀,z₁,slopes⟩:=moment s normal ab.1 Rbig.le ep.le (by linarith) ζp.le τp.le mu F
    (fun r t=>⟨(data r t).1,(data r t).2.2.1,(data r t).2.2.2.2.2⟩) order circles x inside rim.le
  have endpts:=compare a a₂ mu Rbig.le (zero_le_one.trans bp) track F fields _ z₀ _ z₁
  change coreNormalDistance (u (a/Real.exp A)) (u (a/Real.exp x))≤2*τ+2*‖p ⟨A,θ⟩-p ⟨x,θ⟩‖ at endpts
  rw [expx,the_chord_distance_between_unoriented_physical_plane_normals_is_symmetric] at endpts
  change ‖p ⟨A,θ⟩-p ⟨x,θ⟩‖≤6000*(C*(2*ζ/L)+τ+(4*ε)^3) at slopes
  have cube:ε^3≤ε*(1/100000)^2:=by
    calc ε^3=ε*ε^2:=by ring
         _≤_:=mul_le_mul_of_nonneg_left ((sq_le_sq₀ ep.le (by norm_num : 0≤(1/100000:ℝ))).mpr tiny) ep.le
  change coreNormalDistance (u (a/(R/L))) (u (a/L))≤_ at endpts
  dsimp only [τ] at endpts slopes cost
  nlinarith only [endpts,slopes,cost,cube,ep]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_every_original_unmarked_embedded_minimal_punctured_torus_a_physical_fixed_frame_tracks_all_finite_annuli_with_a_strict_eighth_tolerance_improvement_between_their_two_uniformly_trimmed_sampled_planes
