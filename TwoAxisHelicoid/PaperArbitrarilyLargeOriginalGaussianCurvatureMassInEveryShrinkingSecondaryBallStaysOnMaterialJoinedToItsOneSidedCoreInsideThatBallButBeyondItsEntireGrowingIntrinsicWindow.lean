import TwoAxisHelicoid.PaperOnAnyIntermediateScaleResolvingTheTrueOneSidedHeightCeilingEveryCompactPositiveIntervalOfRelativeScalesCarriesSpatiallyConnectedIntrinsicCurvatureMassOutsideTheEntireOriginalWindow
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle MeasureTheory InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem each_spatial_ball_of_any_fixed_secondary_radius_about_the_one_sided_core_contains_arbitrarily_large_compact_original_curvature_mass_joined_to_that_core_inside_the_ball_and_outside_its_entire_growing_intrinsic_window
    (s:PaperSurface){a r S:ℕ→ℝ}(ap:∀i,0<a i)(rp:∀i,0<r i){l:Filter ℕ}{n:E3}{p:ℕ→s.carrier}
    {C e ε:ℝ}(cp:0<C)(ep:0<e)(rows:HasConfinedEscapingPositiveCurvatureBalls s a l n p S r C e ε):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let h:=fun i (q:s.carrier)=>inner ℝ n (X i q-X i (p i))
    let g:=s.physicalInducedMetric
    let μ:=s.physicalRiemannianArea
    ∀R>0,∀H:ℝ,∀ᶠ i in l,∃K:Set s.carrier,IsCompact K ∧
      (∀z∈K,(∃β:Path (p i) z,∀u:unitInterval,dist (X i (β u)) (X i (p i))<R*r i) ∧ 0<h i z ∧
       (S i)⁻¹ < inner ℝ (X i z) n ∧ ¬HasShortPhysicalPath (X i) (p i) z (S i) ∧ ENNReal.ofReal (S i/a i)≤riemannianEDistOf g (p i) z) ∧
      H≤∫ z in K,-2*surfaceGaussianCurvature g z ∂μ:=by
  classical
  intro X h g μ R Rpos H
  let _:=s.physical_sigmaCompactSpace
  let _ :MeasurableSpace s.carrier:=borel s.carrier
  let _ :BorelSpace s.carrier:=⟨rfl⟩
  let _ :IsFiniteMeasureOnCompacts μ:=riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=s.carrier) g
  let F:=fun z:s.carrier=> -2*surfaceGaussianCurvature g z
  have fc:Continuous F:=continuous_const.mul (surfaceGaussianCurvature_continuous g)
  let outside:=fun i (z:s.carrier)=>(∃β:Path (p i) z,∀u:unitInterval,dist (X i (β u)) (X i (p i))<R*r i) ∧ 0<h i z ∧
    (S i)⁻¹ < inner ℝ (X i z) n ∧ ¬HasShortPhysicalPath (X i) (p i) z (S i) ∧ ENNReal.ofReal (S i/a i)≤riemannianEDistOf g (p i) z
  have many(N:ℕ):∀b>0,C*b≤R→∀ᶠ i in l,∃K:Set s.carrier,IsCompact K ∧ (∀z∈K,outside i z ∧ h i z<3*(b*r i)) ∧
    (N:ℝ)*e≤∫ z in K,F z ∂μ:=by
    induction N with
    | zero =>
      intro b bp cb
      exact Eventually.of_forall fun i=>⟨∅,isCompact_empty,fun _ hz=>hz.elim,by simp⟩
    | succ N ih =>
      intro b bp cb
      have sp:0<b/16:=by positivity
      have sl:b/16<b:=by linarith
      have sr:C*(b/16)≤R:=(mul_le_mul_of_nonneg_left sl.le cp.le).trans cb
      filter_upwards [rows b bp b le_rfl,ih (b/16) sp sr] with i row ⟨K,kc,inside,old⟩
      obtain ⟨q,_,bound,mass⟩:=row b (show b∈Icc b b from ⟨le_rfl,le_rfl⟩)
      let B:={z:s.carrier|riemannianEDistOf g q z≤ENNReal.ofReal ((b*r i)/(8*a i))}
      have bc:IsCompact B:=all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s q (div_nonneg (mul_pos bp (rp i)).le (mul_pos (by norm_num) (ap i)).le)
      have small:3*((b/16)*r i)<b*r i/4:=by nlinarith only [mul_pos bp (rp i)]
      have separate:Disjoint K B:=Set.disjoint_left.mpr (by
        intro z kz bz
        have upper: h i z<3*((b/16)*r i):=(inside z kz).2
        have lower:b*r i/4<h i z:=(bound z bz).2.1
        linarith)
      have join:=setIntegral_union separate bc.measurableSet (fc.continuousOn.integrableOn_compact (μ:=μ) kc) (fc.continuousOn.integrableOn_compact (μ:=μ) bc)
      refine ⟨K∪B,kc.union bc,?_,?_⟩
      · intro z hz
        rcases hz with kz|bz
        · have got:=inside z kz
          exact ⟨got.1,got.2.trans (by nlinarith only [mul_lt_mul_of_pos_right sl (rp i)])⟩
        · obtain ⟨⟨β,stay⟩,lo,hi,esc,no,far⟩:=bound z bz
          have positive:0<b*r i/4:=div_pos (mul_pos bp (rp i)) (by norm_num)
          have rr:C*(b*r i)≤R*r i:=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right cb (rp i).le
          exact ⟨⟨⟨β,fun u=>(stay u).trans_le rr⟩,positive.trans lo,esc,no,far⟩,hi⟩
      · rw [join,Nat.cast_succ,add_mul,one_mul]
        exact add_le_add old mass
  obtain ⟨N,above⟩:=exists_nat_gt (H/e)
  have bound:H<(N:ℝ)*e:=(div_lt_iff₀ ep).mp above
  filter_upwards [many N (R/C) (div_pos Rpos cp) (by field_simp;norm_num)] with i ⟨K,kc,inside,large⟩
  exact ⟨K,kc,fun z hz=>(inside z hz).1,bound.le.trans large⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_spatial_ball_of_any_fixed_secondary_radius_about_the_one_sided_core_contains_arbitrarily_large_compact_original_curvature_mass_joined_to_that_core_inside_the_ball_and_outside_its_entire_growing_intrinsic_window
