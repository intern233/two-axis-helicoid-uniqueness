import TwoAxisHelicoid.PaperTheOriginalUnitNormalAtEverySingleMaterialPointHasLocalPhysicalChordSlopeControlledByItsTrueRescaledCurvature
import TwoAxisHelicoid.PaperLocalCenteredSpeedBoundsOnContinuousPathsControlTheirEndpoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold NNReal
/-- High curvature occurs on the same chosen path and while its actual oriented unit normal belongs to the specified cap. This follows by clipping the distance to that cap center and integrating local chord bounds. -/
theorem a_large_change_of_the_clipped_normal_distance_forces_a_high_curvature_sample_inside_the_specified_closed_normal_cap_on_that_very_path
    (s:PaperSurface){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {a B:ℝ}(ap:0<a)(bp:0<B){p q:s.carrier}(γ:Path p q){k:ℝ≥0}
    (lip:LipschitzWith k ((fun w:s.carrier=>a • coordinateToEuclidean (s.position w)) ∘ γ))
    (n:E3)(r:ℝ):
    let F:=fun w:s.carrier=>ν (coordinateToEuclidean (s.position w))
    min (dist (F p) n) r+2*B*(k:ℝ) < min (dist (F q) n) r →
      ∃t:unitInterval,dist (F (γ t)) n≤r ∧ B<surfaceCurvatureScale (fun w=>a • s.position w) (γ t):=by
  intro F gap
  let X:=fun w:s.carrier=>a • coordinateToEuclidean (s.position w)
  let f:=fun t:unitInterval=>min (dist (F (γ t)) n) r
  have nf:Continuous F:=normal.continuous.comp_continuous (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous) (fun p=>⟨p,rfl⟩)
  have nc:Continuous (fun t:unitInterval=>dist (F (γ t)) n):=(nf.comp γ.continuous).dist continuous_const
  by_contra! no
  have bound(t:unitInterval):∀ᶠ u in 𝓝 t,dist (f u) (f t)≤(2*B*(k:ℝ))*dist u t:=by
    by_cases hit:dist (F (γ t)) n≤r
    · have near:=the_true_normal_has_local_centered_chord_slope_bounded_by_twice_any_positive_upper_bound_for_its_rescaled_curvature_at_the_center s normal ap bp (γ t) (no t hit)
      filter_upwards [γ.continuous.continuousAt.tendsto.eventually near] with u chord
      have trunc:LipschitzWith 1 (fun x:ℝ=>min x r):=LipschitzWith.id.min_const r
      have cut:dist (f u) (f t)≤dist (dist (F (γ u)) n) (dist (F (γ t)) n):=by simpa only [f,NNReal.coe_one,one_mul] using trunc.dist_le_mul (dist (F (γ u)) n) (dist (F (γ t)) n)
      have triangle:dist (dist (F (γ u)) n) (dist (F (γ t)) n)≤dist (F (γ u)) (F (γ t)):=by rw [Real.dist_eq];exact abs_dist_sub_le _ _ _
      exact (cut.trans (triangle.trans chord)).trans (by
        have scaled:=mul_le_mul_of_nonneg_left (lip.dist_le_mul u t) (show 0≤2*B by positivity)
        exact scaled.trans_eq (by ring))
    · have fixed:∀ᶠ u in 𝓝 t,r<dist (F (γ u)) n:=nc.continuousAt.eventually_const_lt (lt_of_not_ge hit)
      filter_upwards [fixed] with u hu
      simp only [f,min_eq_right hu.le,min_eq_right (le_of_not_ge hit),dist_self]
      positivity
  have total:=unit_interval_centered_speed_bounds_control_endpoints f bound
  simp only [f,Path.target,Path.source,Real.dist_eq] at total
  linarith only [gap,le_abs_self (min (dist (F q) n) r-min (dist (F p) n) r),total]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_large_change_of_the_clipped_normal_distance_forces_a_high_curvature_sample_inside_the_specified_closed_normal_cap_on_that_very_path
