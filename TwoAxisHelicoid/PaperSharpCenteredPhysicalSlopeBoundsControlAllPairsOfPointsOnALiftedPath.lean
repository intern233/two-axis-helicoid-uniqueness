import TwoAxisHelicoid.PaperLocalCenteredSpeedBoundsOnContinuousPathsControlTheirEndpoints
import TwoAxisHelicoid.PaperEveryContinuousOriginalMaterialGraphInAnEquatorialCylinderHasVanishingLocalSlope
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
/-- Local bounds at each center on an actual interval give the sharp bound
between every two parameters, including each of the two material edges. -/
theorem unit_interval_centered_speed_bounds_control_every_pair
    {E:Type*}[MetricSpace E](Y:unitInterval→E){k:ℝ}
    (near:∀t:unitInterval,∀ᶠ u in 𝓝 t,dist (Y u) (Y t)≤k*dist u t):
    ∀a b:unitInterval,dist (Y a) (Y b)≤k*dist a b:=by
  intro a b
  let f:=Icc.convexComb b a
  have cf:Continuous f:=Icc.continuous_convexComb b a
  have del(u v:unitInterval):dist (f u) (f v)=dist a b*dist u v:=by
    change |(1-(u:ℝ))*(b:ℝ)+(u:ℝ)*(a:ℝ)-((1-(v:ℝ))*(b:ℝ)+(v:ℝ)*(a:ℝ))|=|(a:ℝ)-(b:ℝ)| * |(u:ℝ)-(v:ℝ)|
    rw [←abs_mul];congr 1;ring
  have along(v:unitInterval):∀ᶠ u in 𝓝 v,dist (Y (f u)) (Y (f v))≤(k*dist a b)*dist u v:=by
    filter_upwards [cf.continuousAt.eventually (near (f v))] with u est
    rw [del] at est
    simpa only [mul_assoc] using est
  simpa only [Function.comp_apply,f,Icc.convexComb_one,Icc.convexComb_zero] using
    unit_interval_centered_speed_bounds_control_endpoints (Y ∘ f) along

/-- Uniform flatness makes the actual physical height along every continuous
material lift of a Lipschitz projected path Lipschitz, with arbitrarily small
slope relative to the prescribed planar speed. The threshold applies at once
to all lifts, all paths, and all pairs of parameters. -/
theorem physical_heights_on_lifted_equatorial_paths_have_arbitrarily_small_lipschitz_slope
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N p-m‖<ε ∨ ‖N p+m‖<ε):
    let X:=coordinateToEuclidean ∘ s.position
    ∀ε>0,∃B>0,∀r≥B,∀(G:C(unitInterval,s.carrier))(L:ℝ),
      (∀t,r/2≤‖fixedNormalProjection m (X (G t))‖ ∧ ‖fixedNormalProjection m (X (G t))‖≤2*r ∧ |inner ℝ m (X (G t))|≤r)→
      (∀a b:unitInterval,‖fixedNormalProjection m (X (G a)-X (G b))‖≤L*dist a b)→
      ∀a b:unitInterval,|inner ℝ m (X (G a)-X (G b))|≤(ε*L)*dist a b:=by
  intro X ε ep
  obtain ⟨B,bp,localSlope⟩:=every_continuous_material_family_in_a_large_equatorial_cylinder_obeys_a_local_height_slope_bound s N nc unit orth mu tilt ε ep
  refine ⟨B,bp,?_⟩
  intro r rb G L cyl planar a b
  let h:=fun t:unitInterval=>inner ℝ m (X (G t))
  have bounds(t:unitInterval):∀ᶠ u in 𝓝 t,dist (h u) (h t)≤(ε*L)*dist u t:=by
    filter_upwards [localSlope r rb unitInterval G t (cyl t).1 (cyl t).2.1 (cyl t).2.2] with u small
    change |inner ℝ m (X (G u))-inner ℝ m (X (G t))|≤_
    rw [←inner_sub_right]
    exact small.trans ((mul_le_mul_of_nonneg_left (planar u t) ep.le).trans_eq (mul_assoc _ _ _).symm)
  simpa only [h,Real.dist_eq,inner_sub_right] using unit_interval_centered_speed_bounds_control_every_pair h bounds a b
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.unit_interval_centered_speed_bounds_control_every_pair
#print axioms TwoAxisHelicoid.Paper.physical_heights_on_lifted_equatorial_paths_have_arbitrarily_small_lipschitz_slope
