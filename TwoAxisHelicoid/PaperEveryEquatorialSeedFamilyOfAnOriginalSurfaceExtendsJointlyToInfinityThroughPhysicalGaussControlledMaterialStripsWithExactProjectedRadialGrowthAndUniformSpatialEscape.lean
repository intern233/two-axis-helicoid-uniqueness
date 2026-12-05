import TwoAxisHelicoid.PaperEverySufficientlyFarShallowOriginalMaterialSeedFamilyAdvancesContinuouslyThroughOneTrueEquatorialRadialStripToTheSameAdmissibleBandInTheNextSlowlyMovingFrame
import TwoAxisHelicoid.PaperMatchingFamiliesOfTrueRadialStepsWithAnInvariantSeedConditionGlueToOneJointlyContinuousMaterialFamilyOnTheEntireOutwardHalfLine

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- The true material row occupies the given spherical band at this scale. -/
def IsOriginalEquatorialSeedRow {M T:Type*}(X:M→E3)(u:ℝ→E3)(a d:ℝ)(row:T→M):Prop:=
  ∀y,‖a • X (row y)‖∈Icc 1 (1+d/32) ∧ |inner ℝ (a • X (row y)) (u a)|≤d/32

/-- The old plane projection, actual material chart regularity and spatial
cost are all retained on the entire strip, at every angular parameter. -/
def IsOriginalOutwardRadialChartStrip {M T:Type*}[TopologicalSpace M][ChartedSpace ℂ M]
    (X:M→E3)(u:ℝ→E3)(unit:∀a,‖u a‖=1)(a d:ℝ)(row:T→M)(G:unitInterval×T→M):Prop:=
  let Y:=fun p=>a • X p
  let P:=concentrationPlaneProjection (unit a)
  let v:=fun y=>P (Y (row y))
  ∀(t:unitInterval)(y:T),P (Y (G (t,y)))=AffineMap.lineMap (v y) (((1+d/8)/‖v y‖) • v y) (t:ℝ) ∧
    G (t,y)∈OriginalProjectionChartRegion (P ∘ Y) ∧ dist (Y (G (t,y))) (Y (row y))<5*d ∧
    |inner ℝ (Y (G (t,y))) (u a)-inner ℝ (Y (row y)) (u a)|≤((d/32)/32)*d

/-- The assembled map is defined on the entire physical end in the outward
parameter.  Its true unscaled radii escape at least geometrically stage by
stage, uniformly in the starting row and all angular parameters. -/
theorem every_far_original_equatorial_seed_row_has_one_joint_true_material_transport_to_infinity_with_exact_outward_projection_in_every_chart_and_uniform_escape_of_all_its_rows
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {u:ℝ→E3}(choice:SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) u)
    {T:Type*}[TopologicalSpace T]:
    let X:=coordinateToEuclidean ∘ s.position
    ∃d>0,d≤1/64 ∧ ∃δ>0,∀a∈Ioo (0:ℝ) δ,∀base:C(T,s.carrier),IsOriginalEquatorialSeedRow X u a d base →
      ∃F:C(Ici (0:ℝ)×T,s.carrier),(∀y,F (⟨(0:ℝ),show (0:ℝ)≤0 from le_rfl⟩,y)=base y) ∧
        ∀j:ℕ,let b:=a/(1+d/8)^j
          ∃row:C(T,s.carrier),∃G:C(unitInterval×T,s.carrier),IsOriginalEquatorialSeedRow X u b d row ∧
            IsOriginalOutwardRadialChartStrip X u choice.1 b d row G ∧ (∀y,G (0,y)=row y) ∧
            ∀(t:unitInterval)(y:T),let q:=F (⟨(j:ℝ)+(t:ℝ),add_nonneg j.cast_nonneg t.2.1⟩,y)
              q=G (t,y) ∧ (1+d/8)^j/(2*a)≤‖X q‖ ∧ ‖X q‖≤2*(1+d/8)^j/a := by
  intro X
  obtain ⟨d,dp,ds,δ,δp,advance⟩:=every_sufficiently_far_continuous_family_of_original_equatorial_seeds_has_an_actual_joint_outward_radial_transport_which_can_be_restarted_in_the_next_sampled_plane_frame (T:=T) s normal choice
  refine ⟨d,dp,ds,δ,δp,?_⟩
  intro a ab base initial
  let k:=1+d/8
  have kp:0<k:=by dsimp [k];positivity
  have k1:1≤k:=by dsimp [k];linarith
  let b(j:ℕ):=a/k^j
  have bp(j:ℕ):0<b j:=div_pos ab.1 (pow_pos kp j)
  have small(j:ℕ):b j<δ:=((div_le_self ab.1.le (one_le_pow₀ k1)).trans_lt ab.2)
  have next(j:ℕ):b (j+1)=b j/k:=by dsimp [b];rw [pow_succ,div_div]
  let E:=fun (j:ℕ)(row:C(T,s.carrier))=>IsOriginalEquatorialSeedRow X u (b j) d row
  let K:=fun (j:ℕ)(row:C(T,s.carrier))(G:C(unitInterval×T,s.carrier))=>IsOriginalOutwardRadialChartStrip X u choice.1 (b j) d row G
  have first:E 0 base:=by simpa only [E,b,pow_zero,div_one] using initial
  have step(j:ℕ)(row:C(T,s.carrier))(seeds:E j row):
      ∃G:C(unitInterval×T,s.carrier),(∀y,G (0,y)=row y) ∧ K j row G ∧
        E (j+1) ⟨fun y=>G (1,y),G.continuous.comp (continuous_const.prodMk continuous_id)⟩:=by
    obtain ⟨G,g0,law,last⟩:=advance (b j) ⟨bp j,small j⟩ row seeds
    refine ⟨G,g0,law,?_⟩
    change IsOriginalEquatorialSeedRow X u (b (j+1)) d _
    rw [next]
    exact last
  obtain ⟨F,start,all⟩:=admissible_continuous_seed_families_with_matching_outward_advances_have_one_joint_realization_of_all_strip_laws_to_infinity E K base first step
  refine ⟨F,start,?_⟩
  intro j _
  obtain ⟨row,G,seeds,law,g0,glued⟩:=all j
  refine ⟨row,G,seeds,law,g0,?_⟩
  intro t y q
  have same:q=G (t,y):=glued t y
  let Y:=fun p:s.carrier=>b j • X p
  have control:= (law t y).2.2.1
  change dist (Y (G (t,y))) (Y (row y))<5*d at control
  have nc:=abs_norm_sub_norm_le (Y (G (t,y))) (Y (row y))
  rw [←dist_eq_norm] at nc
  have diff:=abs_le.mp (nc.trans control.le)
  have raw:‖Y (G (t,y))‖∈Icc (1/2:ℝ) 2:=by
    obtain ⟨⟨lo,hi⟩,_⟩:=seeds y
    change 1≤‖Y (row y)‖ at lo
    change ‖Y (row y)‖≤1+d/32 at hi
    exact ⟨by linarith [diff.1],by linarith [diff.2]⟩
  have normalized:‖Y (G (t,y))‖=(a/k^j)*‖X q‖:=by rw [same];exact norm_smul _ _ |>.trans (by rw [Real.norm_of_nonneg (bp j).le])
  rw [normalized] at raw
  obtain ⟨lo,hi⟩:=raw
  have ap:=ab.1
  have powPos:=pow_pos kp j
  rw [div_mul_eq_mul_div,le_div_iff₀ powPos] at lo
  rw [div_mul_eq_mul_div,div_le_iff₀ powPos] at hi
  refine ⟨same,(div_le_iff₀ (by positivity:0<2*a)).2 ?_,(le_div_iff₀ ap).2 ?_⟩ <;> nlinarith only [lo,hi]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_far_original_equatorial_seed_row_has_one_joint_true_material_transport_to_infinity_with_exact_outward_projection_in_every_chart_and_uniform_escape_of_all_its_rows
