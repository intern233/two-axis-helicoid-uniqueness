import TwoAxisHelicoid.PaperAContinuousNonnegativeHeightOnAnEntireTruePhysicalCircleWithOneActualZeroAndACartesianGradientEstimateOnlyOnPositiveSheetsHasUniformAmplitudeIndependentOfTheNumberOfAngularArcs
import TwoAxisHelicoid.PaperThePhysicalRadiusTimesTheActualNormalSlopeOfAllOriginalSurfaceMaterialInOneFarFixedEquatorialConeIsBoundedByAUniformFourthRootOfTheRadiusPlusAUniformMultipleOfItsOwnTrueHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology RealInnerProductSpace ContDiff
theorem every_continuous_zero_extended_original_material_height_on_a_far_circle_that_misses_one_point_of_its_positive_domain_obeys_a_uniform_fourth_root_bound_from_its_true_positive_material_slope_on_that_circle_alone
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m)(c:ℝ):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection mu
    let H(p:s.carrier):=inner ℝ (X p) m
    let S(p:s.carrier):=cartesianSlopeFromPhysicalNormal mu (N (X p))
    ∃d>0,∃B>0,∃M>0,∀R>B,∀u:ℂ→ℝ,ContinuousOn u (sphere 0 R) → (∀z,‖z‖=R→0≤u z) →
      (∃w:ℂ,‖w‖=R ∧ u w=0) →
      (∀z:ℂ,‖z‖=R→0<u z→ DifferentiableAt ℝ u z ∧ ∃p:s.carrier,P (X p)=z ∧ u z=H p-c ∧ |H p|≤d*R ∧ utsMgGrad u z=S p) →
      ∀z:ℂ,‖z‖=R → u z≤M*R^(1/4:ℝ):=by
  intro X P H S
  obtain ⟨d,dp,R₀,Rp,C,cp,K,kp,speed⟩:=one_pair_of_surface_constants_bounds_the_true_logarithmic_speed_at_every_far_original_material_mark_of_one_fixed_equatorial_cone_by_the_fourth_root_of_its_physical_radius_plus_the_absolute_physical_height_without_any_individual_spiral_cost s normal mu fixed
  let L:=C+K*|c|
  have lp:0<L:=add_pos_of_pos_of_nonneg cp (mul_nonneg kp.le (abs_nonneg c))
  let M:=(L/K)*Real.exp (Real.pi*K)
  refine ⟨d,dp,max R₀ 1,Rp.trans_le (le_max_left ..),M,mul_pos (div_pos lp kp) (Real.exp_pos _),?_⟩
  intro R cut u cu nn zero field z hz
  have high:R₀<R:=(le_max_left ..).trans_lt cut
  have r1:1≤R:=(le_max_right ..).trans cut.le
  have rp:0<R:=Rp.trans high
  let E:=R^(1/4:ℝ)
  have e1:1≤E:=Real.one_le_rpow r1 (by norm_num)
  have pay(w:ℂ)(hw:‖w‖=R)(pos:0<u w):DifferentiableAt ℝ u w ∧ R*‖utsMgGrad u w‖≤L*E+K*u w:=by
    obtain ⟨diff,p,proj,ht,small,read⟩:=field w hw pos
    have rd:‖P (X p)‖=R:=by rw [proj,hw]
    have v:=speed p (rd ▸ high) (rd ▸ small)
    change ‖P (X p)‖*‖S p‖≤C*‖P (X p)‖^(1/4:ℝ)+K*|H p| at v
    rw [rd,←read] at v
    have id:H p=u w+c:=by linarith only [ht]
    have cr:|H p|≤u w+|c|:=by rw [id];simpa only [abs_of_pos pos] using abs_add_le (u w) c
    have cstretch:K*|c|≤(K*|c|)*E:=le_mul_of_one_le_right (mul_nonneg kp.le (abs_nonneg c)) e1
    refine ⟨diff,?_⟩
    change R*‖utsMgGrad u w‖≤C*E+K*|H p| at v
    dsimp only [L]
    linarith only [v,mul_le_mul_of_nonneg_left cr kp.le,cstretch]
  have res:= a_continuous_nonnegative_height_on_a_physical_circle_with_one_zero_and_a_gradient_estimate_only_where_it_is_positive_has_amplitude_at_most_the_additive_charge_over_the_relative_coefficient_times_its_angular_gronwall_factor u rp (mul_nonneg lp.le (zero_le_one.trans e1)) kp cu nn zero pay z hz
  exact res.trans_eq (by dsimp only [M];ring)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_continuous_zero_extended_original_material_height_on_a_far_circle_that_misses_one_point_of_its_positive_domain_obeys_a_uniform_fourth_root_bound_from_its_true_positive_material_slope_on_that_circle_alone
