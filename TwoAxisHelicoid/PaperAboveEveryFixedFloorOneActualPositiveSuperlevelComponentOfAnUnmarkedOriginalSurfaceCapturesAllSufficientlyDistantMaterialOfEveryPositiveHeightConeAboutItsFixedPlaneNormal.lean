import TwoAxisHelicoid.PaperOnEveryUnmarkedOriginalSurfaceAnyTwoMaterialPointsOfComparableHeightAndBoundedRelativeRadiusAboveOneLargeLevelJoinInsideTheTrueHalfHeightSuperlevelWithoutAnyAxialLine
import TwoAxisHelicoid.PaperArbitraryPositiveScalesOfEveryGenuineUnmarkedOriginalSurfaceHaveActualOriginalMaterialInEveryPrescribedUnscaledOpenBallOfThreeSpace
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- The same component catches the far parts of *all* positive cones,
without any geometric straight line or any chosen material ray. -/
theorem above_every_fixed_height_floor_one_original_superlevel_component_of_an_unmarked_surface_contains_all_sufficiently_high_material_in_every_positive_cone_around_the_fixed_spiral_axis
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m)(b:ℝ):
    let X:=coordinateToEuclidean ∘ s.position
    let h:=fun p=>inner ℝ (X p) m
    ∃o:s.carrier,b<h o ∧ ∀K:ℝ,∃T>0,∀p:s.carrier,T≤h p → ‖X p‖≤K*h p → p∈connectedComponentIn {w:s.carrier|b<h w} o:=by
  classical
  intro X h
  obtain ⟨R,rp,marks⟩:=every_unmarked_original_surface_has_material_of_comparable_positive_height_within_three_times_each_large_radius_along_any_unit_direction s mu
  have get:=any_two_sufficiently_high_material_marks_within_one_fixed_multiple_of_the_same_positive_height_scale_of_an_unmarked_original_surface_join_above_half_that_height s normal mu fixed
  obtain ⟨W,wp,base⟩:=get 6
  let H:=max (max W R) (2*|b|+1)
  have wr:W≤H:=(le_max_left W R).trans (le_max_left ..)
  have rr:R≤H:=(le_max_right W R).trans (le_max_left ..)
  have hp:0<H:=wp.trans_le wr
  have above:b<H/2:=by have e:=le_max_right (max W R) (2*|b|+1);change b < max (max W R) (2*|b|+1)/2;linarith only [e,le_abs_self b]
  let mark(t:ℝ):s.carrier:=if ht:R≤t then (marks t ht).choose else (marks R le_rfl).choose
  have law(t:ℝ)(ht:H≤t):t≤h (mark t) ∧ ‖X (mark t)‖≤3*t:=by
    simpa only [mark,dite_eq_left (rr.trans ht)] using (marks t (rr.trans ht)).choose_spec
  let U:={w:s.carrier|b<h w}
  let comp(t:ℝ):=connectedComponentIn U (mark t)
  have link(t v:ℝ)(ht:H≤t)(tv:t≤v)(vt:v≤2*t):comp t=comp v:=by
    have t0:0<t:=hp.trans_le ht
    have mt:=law t ht
    have mv:=law v (ht.trans tv)
    have near:=base t (wr.trans ht) (mark t) (mark v) (by linarith only [mt.2,t0]) (by linarith only [mv.2,vt]) mt.1 (tv.trans mv.1)
    have cover:{w:s.carrier|t/2<h w}⊆U:=fun w hw=>show b<h w from (show b<t/2 by linarith only [above,ht]).trans hw
    exact connectedComponentIn_eq (connectedComponentIn_mono (mark t) cover near)
  let unit(k:ℕ):=H*2^k
  have upper(k:ℕ):H≤unit k:=by
    dsimp only [unit];nth_rw 1 [←mul_one H];exact mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : 1≤(2:ℝ))) hp.le
  have chain(k:ℕ):comp H=comp (unit k):=by
    induction k with
    | zero=>simp [unit]
    | succ k ih=>
      apply ih.trans
      have eq:unit (k+1)=2*unit k:=by dsimp [unit];rw [pow_succ];ring
      apply link _ _ (upper k) _ eq.le
      rw [eq];linarith only [hp.trans_le (upper k)]
  have tail(t:ℝ)(ht:H≤t):comp H=comp t:=by
    obtain ⟨k,lo,hi⟩:=exists_nat_pow_near ((one_le_div hp).mpr ht) (show 1<(2:ℝ) by norm_num)
    have low:unit k≤t:=by simpa only [unit,mul_comm H] using (le_div_iff₀ hp).mp lo
    have high:t≤2*unit k:=by have hi':=(div_lt_iff₀ hp).mp hi;rw [pow_succ] at hi';dsimp only [unit];nlinarith only [hi']
    exact (chain k).trans (link _ _ (upper k) low high)
  refine ⟨mark H,(show b<H by linarith only [above,hp]).trans_le (law _ le_rfl).1,?_⟩
  intro K
  obtain ⟨T,_,close⟩:=get (max K 3)
  refine ⟨max H T,hp.trans_le (le_max_left ..),?_⟩
  intro p far small
  let t:=h p
  have ht:H≤t:=(le_max_left H T).trans far
  have th:T≤t:=(le_max_right H T).trans far
  have mt:=law t ht
  have tp:0<t:=hp.trans_le ht
  have near:=close t th (mark t) p (mt.2.trans (mul_le_mul_of_nonneg_right (le_max_right K 3) tp.le)) (small.trans (mul_le_mul_of_nonneg_right (le_max_left K 3) tp.le)) mt.1 le_rfl
  have cover:{w:s.carrier|t/2<h w}⊆U:=fun w hw=>show b<h w from (show b<t/2 by linarith only [above,ht]).trans hw
  change p∈comp H
  rw [tail t ht]
  exact connectedComponentIn_mono (mark t) cover near
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.above_every_fixed_height_floor_one_original_superlevel_component_of_an_unmarked_surface_contains_all_sufficiently_high_material_in_every_positive_cone_around_the_fixed_spiral_axis
