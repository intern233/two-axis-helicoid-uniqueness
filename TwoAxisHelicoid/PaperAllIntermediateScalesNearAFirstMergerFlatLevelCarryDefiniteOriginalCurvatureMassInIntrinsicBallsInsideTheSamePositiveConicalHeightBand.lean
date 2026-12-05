import TwoAxisHelicoid.PaperAnActualPositiveCurvatureSuccessorAtAFirstMergerForcesDefiniteIntrinsicCurvatureMassInABallContainedStrictlyAboveItsOriginalCore
import TwoAxisHelicoid.PaperAtEveryNonzeroFirstMergerFlatLevelOneSetOfThresholdsForcesOriginalPositiveCurvatureOnThePositiveSideOfEveryNearbyCoreAtEveryIntermediateScale
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle MeasureTheory InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem each_intermediate_scale_near_a_nonzero_first_merger_flat_level_contains_a_true_intrinsic_ball_of_uniform_positive_curvature_mass_in_a_controlled_open_height_band :
    ∃C>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3},w≠0→inner ℝ w n=0→IsFlatBlowdownPlane D.atlas n 0→
    ∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    let g:=s.physicalInducedMetric
    let μ:=s.physicalRiemannianArea
    ∃M>0,∃ρ>0,∃e>0,∀ᶠ i in (D.l:Filter ℕ),∀p:s.carrier,dist (X i p) w<ρ → ∀t:ℝ,0<t→t<ρ→M<t*κ i p→
      ∃q:s.carrier,let B:={z:s.carrier|riemannianEDistOf g q z≤ENNReal.ofReal (t/(8*a i))}
        (∀z∈B,dist (X i z) (X i p)<C*t ∧ t/4< inner ℝ n (X i z-X i p) ∧ inner ℝ n (X i z-X i p)<3*t) ∧
        e≤∫ z in B,-2*surfaceGaussianCurvature g z ∂μ := by
  obtain ⟨C,cp,all⟩:=all_original_material_centers_near_each_nonzero_first_merger_flat_level_have_a_positive_curvature_successor_of_definite_normal_height_at_every_intermediate_scale_with_common_constants
  refine ⟨C+1,by linarith,?_⟩
  intro s core a D w n nz wh flat ν normal X κ g μ
  obtain ⟨M,mp,ρ,rp,ε,ep,ok⟩:=all D nz wh flat normal
  have masspos:0<smallMassThreshold*min 1 ((ε/16)^2):=mul_pos smallMassThreshold_pos (lt_min zero_lt_one (sq_pos_of_pos (div_pos ep (by norm_num))))
  refine ⟨M,mp,ρ,rp,_,masspos,ok.mono ?_⟩
  intro i test p close t tp near high
  obtain ⟨q,rad,lo,hi,curve⟩:=test p close t tp near high
  have ap:=D.marks.positive i
  refine ⟨q,?_,an_original_curvature_mark_of_scale_independent_positive_product_carries_a_fixed_amount_of_true_gaussian_curvature_mass_in_its_physical_intrinsic_ball s q ap tp ep curve⟩
  intro z member
  have rr:0<t/(8*a i):=div_pos tp (mul_pos (by norm_num) ap)
  have orig:=ambient_distance_le_marked_intrinsic_radius s.physicalInducedMetric s.smooth (fun _ _ _=>rfl) rr.le member
  have step:dist (X i q) (X i z)≤t/8:=by
    change dist (a i • _) (a i • _)≤t/8
    rw [dist_smul₀,Real.norm_of_nonneg ap.le]
    have mul:=mul_le_mul_of_nonneg_left orig ap.le
    convert mul using 1
    field_simp
  have part:=dist_triangle (X i z) (X i q) (X i p)
  rw [dist_comm (X i z) (X i q)] at part
  have osc:=abs_real_inner_le_norm n (X i z-X i q)
  rw [flat.1,one_mul,←dist_eq_norm,dist_comm (X i z) (X i q)] at osc
  have o:=abs_le.mp (osc.trans step)
  have add:inner ℝ n (X i z-X i p)=inner ℝ n (X i z-X i q)+inner ℝ n (X i q-X i p):=by rw [←inner_add_right];congr 1;abel
  exact ⟨by linarith only [part,step,rad,tp],by linarith only [add,o.1,lo,tp],by linarith only [add,o.2,hi,tp]⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_intermediate_scale_near_a_nonzero_first_merger_flat_level_contains_a_true_intrinsic_ball_of_uniform_positive_curvature_mass_in_a_controlled_open_height_band
