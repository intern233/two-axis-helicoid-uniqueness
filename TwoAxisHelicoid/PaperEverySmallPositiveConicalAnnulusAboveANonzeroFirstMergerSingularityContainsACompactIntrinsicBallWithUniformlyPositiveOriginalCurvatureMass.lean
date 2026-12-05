import TwoAxisHelicoid.PaperAllIntermediateScalesNearAFirstMergerFlatLevelCarryDefiniteOriginalCurvatureMassInIntrinsicBallsInsideTheSamePositiveConicalHeightBand
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle MeasureTheory InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace


theorem every_sufficiently_small_fixed_positive_conical_height_annulus_at_a_nonzero_primary_flat_level_singularity_has_an_actual_compact_intrinsic_ball_of_definite_curvature_mass :
    ∃C>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3},w≠0→w∈D.P→inner ℝ w n=0→IsFlatBlowdownPlane D.atlas n 0→
    ∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let h:=fun i (q:s.carrier)=>inner ℝ n (X i q-w)
    let g:=s.physicalInducedMetric
    let μ:=s.physicalRiemannianArea
    ∃ρ>0,∃e>0,∀t>0,t<ρ→∀ᶠ i in (D.l:Filter ℕ),∃B:Set s.carrier,IsCompact B ∧
      (∀z∈B,dist (X i z) w≤C*t ∧ t/8<h i z ∧ h i z<4*t ∧ dist (X i z) w≤(8*C)*h i z) ∧
      e≤∫ z in B,-2*surfaceGaussianCurvature g z ∂μ := by
  obtain ⟨C,cp,all⟩:=each_intermediate_scale_near_a_nonzero_first_merger_flat_level_contains_a_true_intrinsic_ball_of_uniform_positive_curvature_mass_in_a_controlled_open_height_band
  refine ⟨C+1,by linarith,?_⟩
  intro s core a D w n nz ws wh flat ν normal X h g μ
  obtain ⟨M,_,ρ,rp,e,ep,test⟩:=all D nz wh flat normal
  refine ⟨ρ,rp,e,ep,?_⟩
  intro t tp small
  have innerRad:0<t/16:=div_pos tp (by norm_num)
  have seeds:=D.singular w ws (ball w (t/16)) (Metric.ball_mem_nhds _ innerRad) (M/t)
  filter_upwards [test,D.finer seeds] with i good ⟨p,atw,curv⟩
  have near:dist (X i p) w<t/16:=mem_ball.mp atw
  have hot:= (div_lt_iff₀ tp).mp curv
  obtain ⟨q,inside,mass⟩:=good p (near.trans (by linarith)) t tp small (by simpa only [mul_comm] using hot)
  let B:={z:s.carrier|riemannianEDistOf g q z≤ENNReal.ofReal (t/(8*a i))}
  have rr:0<t/(8*a i):=div_pos tp (mul_pos (by norm_num) (D.marks.positive i))
  refine ⟨B,all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s q rr.le,?_,mass⟩
  intro z member
  obtain ⟨radius,lo,hi⟩:=inside z member
  have ht:=abs_real_inner_le_norm n (X i p-w)
  rw [flat.1,one_mul,←dist_eq_norm] at ht
  have h0:=abs_le.mp (ht.trans near.le)
  have eq:h i z=inner ℝ n (X i z-X i p)+inner ℝ n (X i p-w):=by dsimp only [h];rw [←inner_add_right];congr 1;abel
  have d:=dist_triangle (X i z) (X i p) w
  have rad:dist (X i z) w≤(C+1)*t:=by linarith only [tp,near,d,radius]
  have low:t/8<h i z:=by linarith only [eq,h0.1,lo,tp]
  have bound:(C+1)*t≤(8*(C+1))*h i z:=by nlinarith only [mul_nonneg (show 0≤C+1 by linarith) (show 0≤8*h i z-t by linarith only [low])]
  exact ⟨rad,low,by linarith only [eq,h0.2,hi,tp],rad.trans bound⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_sufficiently_small_fixed_positive_conical_height_annulus_at_a_nonzero_primary_flat_level_singularity_has_an_actual_compact_intrinsic_ball_of_definite_curvature_mass
