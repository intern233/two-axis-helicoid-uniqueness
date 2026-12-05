import TwoAxisHelicoid.PaperAtEveryTruePhysicalRadiusInAnyTrackedFixedFrameAnnulusTheActualNormalDeterminedCartesianSlopesOfAllShallowOriginalMaterialSamplesHaveArbitrarilySmallDiameterIndependentOfTheFrameTolerance
import TwoAxisHelicoid.PaperAnActualOriginalFixedFrameSpiralsStrictMaterialTurnOrderAndItsArbitrarilyThinInnerWindowTransferExactlyToItsCanonicalPositiveRadianLogarithmicHeight
import TwoAxisHelicoid.PaperOnEveryActualFiniteFixedFrameOriginalMaterialSpiralTheCanonicalHeightIsAnalyticLogMinimalAndTheSingleNormalizedDominantHorizontalCoordinateHasItsTrueHolomorphicGaussMapAndExactDifferential

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace

/-- Actual sampled normals give arbitrarily small oscillation of the slopes
of the canonical positive-radian log height of this very material rectangle.
No angular width or upper radius enters the threshold. -/
theorem on_every_actual_fixed_frame_original_material_rectangle_the_cartesian_slopes_of_its_canonical_log_height_on_each_true_angular_circle_are_uniformly_arbitrarily_close_independently_of_the_tracking_aperture
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {u:ℝ→E3}(choice:SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) u):
    let X:=coordinateToEuclidean ∘ s.position
    ∃η>0,∀ε∈Ioc (0:ℝ) η,∀τ>0,∃δ>0,∀a∈Ioo (0:ℝ) δ,∀m:E3,∀mu:‖m‖=1,∀R≥1,∀B≥0,
      (∀r∈Icc (1:ℝ) R,‖u (a/r)-m‖≤ε ∨ ‖u (a/r)+m‖≤ε) →
      ∀F:C(Icc (1:ℝ) R × Icc (0:ℝ) B,s.carrier),
      (∀(r:Icc (1:ℝ) R)(y:Icc (0:ℝ) B),let q:=F (r,y)
        concentrationPlaneProjection mu (a • X q)=r.val • orientationRay (y.val:OrientationCircle) ∧
          |inner ℝ (a • X q) m|≤8*ε*r.val ∧ (‖N (X q)-m‖≤2*ε ∨ ‖N (X q)+m‖≤2*ε)) →
      let p:=materialCartesianSlopeOfLogHeight (originalFixedFrameLogHeight s F a m) 1
      ∀z∈originalFixedFrameLogDomain R B,∀w∈originalFixedFrameLogDomain R B,z.re=w.re→‖p z-p w‖≤τ:=by
  intro X
  obtain ⟨η,ηp,readout⟩:=all_shallow_original_material_samples_on_the_same_true_projected_circle_in_a_tracked_fixed_frame_have_arbitrarily_small_actual_cartesian_slope_diameter_independently_of_the_tracking_aperture s normal choice
  refine ⟨min η (1/16),lt_min ηp (by norm_num),?_⟩
  intro ε eb τ tp
  have ep:=eb.1
  have es:ε≤1/16:=eb.2.trans (min_le_right _ _)
  obtain ⟨δ,δp,osc⟩:=readout ε ⟨ep,eb.2.trans (min_le_left _ _)⟩ τ tp
  refine ⟨δ,δp,?_⟩
  intro a ab m mu R rp B bp tracking F marks p
  let Ω:=originalFixedFrameLogDomain R B
  obtain ⟨_,_,analytic⟩:=every_true_fixed_frame_original_material_rectangle_has_one_normalized_dominant_horizontal_coordinate_with_the_true_log_minimal_height_and_holomorphic_gauss_field s normal ab.1 rp bp ep.le es mu F (fun r y=>(marks r y).1) (fun r y=>(marks r y).2.2) 0 0
  have RR:0<R:=zero_lt_one.trans_le rp
  let point(t:ℂ)(tt:t∈Ω):s.carrier:=
    let closed:=originalFixedFrameLogDomain_subset_closed RR tt
    F (⟨Real.exp t.re,closed.1⟩,⟨t.im/(2*Real.pi),closed.2⟩)
  have exactSlope(t:ℂ)(tt:t∈Ω):cartesianSlopeFromPhysicalNormal mu (N (X (point t tt)))=p t:=by
    let closed:=originalFixedFrameLogDomain_subset_closed RR tt
    let r:Icc (1:ℝ) R:=⟨Real.exp t.re,closed.1⟩
    let y:Icc (0:ℝ) B:=⟨t.im/(2*Real.pi),closed.2⟩
    have law:=(analytic t tt).2.2.2.2.1 closed
    have tr:=(near_either_fixed_normal_pole_the_vertical_component_is_separated_from_zero_and_the_horizontal_component_is_small mu (marks r y).2.2).1
    apply the_fixed_frame_normal_slope_identity_recovers_the_cartesian_gradient_from_either_orientation mu _ law
    intro no
    change inner ℝ (N (X (point t tt))) m=0 at no
    change 1-2*ε≤|inner ℝ (N (X (point t tt))) m| at tr
    rw [no,abs_zero] at tr;linarith only [tr,es]
  have geom(t:ℂ)(tt:t∈Ω):‖concentrationPlaneProjection mu (a • X (point t tt))‖=Real.exp t.re ∧
      |inner ℝ (a • X (point t tt)) m|≤8*ε*Real.exp t.re:=by
    let closed:=originalFixedFrameLogDomain_subset_closed RR tt
    let r:Icc (1:ℝ) R:=⟨Real.exp t.re,closed.1⟩
    let y:Icc (0:ℝ) B:=⟨t.im/(2*Real.pi),closed.2⟩
    refine ⟨?_,(marks r y).2.1⟩
    rw [show concentrationPlaneProjection mu (a • X (point t tt))=r.val • orientationRay (y.val:OrientationCircle) from (marks r y).1,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,orientationRay_norm,mul_one]
  intro z zz w ww same
  have rad:Real.exp z.re∈Icc 1 R:=(originalFixedFrameLogDomain_subset_closed RR zz).1
  rw [←exactSlope z zz,←exactSlope w ww]
  apply osc a ab (Real.exp z.re) rad.1 m mu (tracking _ rad) (point z zz) (point w ww)
  intro v member
  rcases Set.mem_insert_iff.mp member with eq|eq
  · exact eq ▸ geom z zz
  · rw [Set.mem_singleton_iff.mp eq,same];exact geom w ww

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_every_actual_fixed_frame_original_material_rectangle_the_cartesian_slopes_of_its_canonical_log_height_on_each_true_angular_circle_are_uniformly_arbitrarily_close_independently_of_the_tracking_aperture
