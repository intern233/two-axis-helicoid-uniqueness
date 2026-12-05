import TwoAxisHelicoid.PaperEveryOriginalPointOverATrackedFixedPlaneAnnulusInsideItsInvariantHeightConeHasSmallGaussTiltAndCurvatureWithTheExactInverseRadiusDecayOnTheWholeAnnulus
import TwoAxisHelicoid.PaperTheUnorientedSpatialNormalOscillationAlongAnActualProjectedMaterialCircleControlsTheDiameterOfItsTrueCartesianSlopesWhenTheWholeCircleIsShallowInOneFixedFrame
import TwoAxisHelicoid.PaperTheActualAnalyticHeightAndPhysicalSteepestSlopeOfEveryContinuousCartesianSectionOfTheOriginalDilatedSurfaceRecoverItsTrueFramedNormalAndSatisfyTheClassicalMinimalGraphEquation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace

/-- The Cartesian gradient of a transverse material graph, computed solely
from its true physical normal. Either orientation gives the same gradient. -/
def cartesianSlopeFromPhysicalNormal {m:E3}(mu:‖m‖=1)(n:E3):ℂ:=
  (-(inner ℝ n m))⁻¹ • concentrationPlaneProjection mu n

theorem the_fixed_frame_normal_slope_identity_recovers_the_cartesian_gradient_from_either_orientation
    {m n:E3}(mu:‖m‖=1){p:ℂ}(vert:inner ℝ n m≠0)
    (law:concentrationPlaneProjection mu n=(-(inner ℝ n m)) • p):
    cartesianSlopeFromPhysicalNormal mu n=p:=by
  unfold cartesianSlopeFromPhysicalNormal
  rw [law,smul_smul,inv_mul_cancel₀ (neg_ne_zero.mpr vert),one_smul]

/-- Arbitrary accuracy τ is independent of the frozen tracking aperture ε.
The physical radius can be taken anywhere in the tracked annulus. All such
original material points may be compared, including any two endpoints or
interior angles of a common lifted turn. -/
theorem all_shallow_original_material_samples_on_the_same_true_projected_circle_in_a_tracked_fixed_frame_have_arbitrarily_small_actual_cartesian_slope_diameter_independently_of_the_tracking_aperture
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {u:ℝ→E3}(choice:SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) u):
    let X:=coordinateToEuclidean ∘ s.position
    ∃η>0,∀ε∈Ioc (0:ℝ) η,∀τ>0,∃δ>0,∀a∈Ioo (0:ℝ) δ,∀r≥1,∀m:E3,∀mu:‖m‖=1,
      (‖u (a/r)-m‖≤ε ∨ ‖u (a/r)+m‖≤ε) → ∀p q:s.carrier,
      (∀v∈({p,q}:Set s.carrier),‖concentrationPlaneProjection mu (a • X v)‖=r ∧ |inner ℝ (a • X v) m|≤8*ε*r) →
      ‖cartesianSlopeFromPhysicalNormal mu (N (X p))-cartesianSlopeFromPhysicalNormal mu (N (X q))‖≤τ:=by
  intro X
  obtain ⟨η,ηp,accuracy⟩:=at_each_single_fixed_physical_radius_in_any_tracked_annulus_all_original_material_inside_its_invariant_height_cone_approaches_the_same_actually_sampled_plane_to_arbitrarily_high_accuracy_independent_of_the_tracking_tolerance s normal choice
  obtain ⟨η',ηp',vertical⟩:=every_material_point_in_a_finite_fixed_frame_tracking_annulus_with_normalized_height_at_most_eight_times_the_tracking_tolerance_has_small_true_gauss_tilt_and_inverse_radial_curvature s normal choice
  refine ⟨min η (min η' (1/16)),lt_min ηp (lt_min ηp' (by norm_num)),?_⟩
  intro ε eb τ tp
  have ep:=eb.1
  have tiny:ε≤1/16:=eb.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨b₁,bp₁,all⟩:=accuracy ε ⟨ep,eb.2.trans (min_le_left _ _)⟩ (τ/8) (by positivity)
  obtain ⟨b₂,bp₂,frame⟩:=vertical ε ⟨ep,eb.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  refine ⟨min b₁ b₂,lt_min bp₁ bp₂,?_⟩
  intro a ab r r1 m mu tracking p q samples
  let P:=concentrationPlaneProjection mu
  let n:=fun w:s.carrier=>N (X w)
  let g:=fun w:s.carrier=>cartesianSlopeFromPhysicalNormal mu (n w)
  have marked(w:s.carrier)(hw:w∈({p,q}:Set s.carrier)):
      (‖n w-u (a/r)‖≤τ/8 ∨ ‖n w+u (a/r)‖≤τ/8) ∧ 1/2≤|inner ℝ (n w) m| ∧
        ‖g w‖≤1 ∧ P (n w)=(-(inner ℝ (n w) m)) • g w:=by
    obtain ⟨pr,height⟩:=samples w hw
    have nd:=(all a ⟨ab.1,ab.2.trans_le (min_le_left _ _)⟩ r r1 m mu tracking w pr height).2
    have til:=(frame a ⟨ab.1,ab.2.trans_le (min_le_right _ _)⟩ r r1 m mu tracking w pr height).2
    obtain ⟨v,h⟩:=near_either_fixed_normal_pole_the_vertical_component_is_separated_from_zero_and_the_horizontal_component_is_small mu til
    let A:=inner ℝ (n w) m
    have vp:1/2≤|A|:=by change 1-2*ε≤|A| at v;linarith only [v,tiny]
    have az:A≠0:=by intro eq;rw [eq,abs_zero] at vp;linarith
    have size:‖P (n w)‖≤|A|:=by change ‖P (n w)‖≤2*ε at h;linarith only [h,tiny,vp]
    have grad:‖g w‖≤1:=by
      change ‖(-A)⁻¹ • P (n w)‖≤1
      rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_neg,←div_eq_inv_mul,div_le_one (abs_pos.mpr az)]
      exact size
    refine ⟨nd.imp le_of_lt le_of_lt,vp,grad,?_⟩
    change P (n w)=(-A) • ((-A)⁻¹ • P (n w))
    rw [smul_smul,mul_inv_cancel₀ (neg_ne_zero.mpr az),one_smul]
  have pp:=marked p (by simp)
  have qq:=marked q (by simp)
  have result:=all_true_shallow_cartesian_slopes_over_a_single_physical_circle_have_diameter_at_most_eight_times_their_common_unoriented_normal_tolerance mu pp.1 qq.1 pp.2.1 qq.2.2.1 pp.2.2.2 qq.2.2.2
  exact result.trans_eq (by ring)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_shallow_original_material_samples_on_the_same_true_projected_circle_in_a_tracked_fixed_frame_have_arbitrarily_small_actual_cartesian_slope_diameter_independently_of_the_tracking_aperture
