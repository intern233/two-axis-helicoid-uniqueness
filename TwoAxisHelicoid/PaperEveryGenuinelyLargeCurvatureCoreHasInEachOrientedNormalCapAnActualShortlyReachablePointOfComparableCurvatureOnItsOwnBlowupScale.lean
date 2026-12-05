import TwoAxisHelicoid.PaperAChangeOfTheClippedNormalDistanceAlongOneRectifiableMaterialConnectorForcesCurvatureInsideTheSpecifiedGaussCapOnThatSamePath
import TwoAxisHelicoid.PaperEveryOriginalCurvatureCoreWithEnoughRoomReachesAllTrueOrientedNormalCapsWithinAFixedMultipleOfItsOwnCurvatureLength
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold NNReal

private theorem path_tail (s:PaperSurface)(X:s.carrier→E3){p q:s.carrier}(γ:Path p q)
    {k:ℝ≥0}(lip:LipschitzWith k (X ∘ γ))(t:unitInterval):HasShortPhysicalPath X q (γ t) k:=by
  let μ:=fun u:unitInterval=>max t u
  have continuous:Continuous μ:=continuous_const.max continuous_id
  have lc:LipschitzWith 1 μ:=by
    have one:LipschitzWith 1 (fun x:ℝ=>max (t:ℝ) x):=LipschitzWith.id.const_max _
    apply LipschitzWith.of_dist_le_mul
    exact fun x y=>one.dist_le_mul (x:ℝ) (y:ℝ)
  let η:Path (γ t) q:=⟨⟨γ ∘ μ,γ.continuous.comp continuous⟩,by simp [μ],by simp [μ,max_eq_right (show t≤1 from t.property.2)]⟩
  apply HasShortPhysicalPath.reversed
  refine ⟨η,k,le_rfl,?_⟩
  exact (show LipschitzWith (k*1) (X ∘ η) from lip.comp lc) |> (by simpa using ·)

/-- Every high-curvature center with exterior room has comparably curved actual material points in every prescribed oriented normal cap, on the very same controlled length scale. -/
theorem every_exterior_large_curvature_seed_realizes_each_prescribed_normal_cap_on_a_short_material_path_at_a_point_of_curvature_comparable_to_the_seed
    (s:PaperSurface){M:Set E3}(hs:s.image=M){ν:E3→E3}(normal:IsGeometricUnitNormalField M ν)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M ν S)(ε:ℝ)(ep:0<ε):
    ∃A C c:ℝ,0≤A ∧ 0<C ∧ 0<c ∧ ∀a:ℝ,0<a →
    let X:=fun w:s.carrier=>a • coordinateToEuclidean (s.position w)
    let κ:=surfaceCurvatureScale (fun w=>a • s.position w)
    let F:=fun w:s.carrier=>ν (coordinateToEuclidean (s.position w))
    ∀p:s.carrier,0<κ p → a*A+C/κ p<‖X p‖ → ∀n:E3,‖n‖=1 →
      ∃w:s.carrier,HasShortPhysicalPath X p w (C/κ p) ∧ dist (F w) n<ε ∧ c*κ p<κ w:=by
  subst M
  obtain ⟨A,C,an,cp,reach⟩:=every_original_material_curvature_core_with_exterior_room_reaches_every_oriented_normal_cap_within_a_fixed_multiple_of_its_own_curvature_length s rfl normal hS (ε/8) (by positivity)
  let c:=min (1/2:ℝ) (ε/(32*C))
  have cpos:0<c:=lt_min (by norm_num) (by positivity)
  have c1:c≤1/2:=min_le_left _ _
  have cs:c*(32*C)≤ε:=(le_div_iff₀ (show 0<32*C by positivity)).mp (min_le_right _ _)
  refine ⟨A,C,c,an,cp,cpos,?_⟩
  intro a ap X κ F p kp ext n un
  by_cases here:dist (F p) n<ε
  · refine ⟨p,?_,here,?_⟩
    · exact ⟨Path.refl p,0,(div_pos cp kp).le,by simpa only [Path.refl_apply,Function.comp_def] using (LipschitzWith.const (X p))⟩
    · nlinarith only [mul_le_mul_of_nonneg_right c1 kp.le,kp]
  obtain ⟨q,path,near⟩:=reach a ap p kp ext n un
  obtain ⟨γ,k,hk,lip⟩:=path.reversed
  have near':dist (F q) n<ε/8:=near
  have budget:2*(c*κ p)*(k:ℝ)≤ε/16:=by
    have pos:0≤2*(c*κ p):=by positivity
    calc
      _≤2*(c*κ p)*(C/κ p):=mul_le_mul_of_nonneg_left hk pos
      _=2*c*C:=by field_simp [kp.ne']
      _≤ε/16:=by linarith only [cs]
  have gap:min (dist (F q) n) (ε/2)+2*(c*κ p)*(k:ℝ) < min (dist (F p) n) (ε/2):=by
    rw [min_eq_right (by linarith only [here,ep]: ε/2≤dist (F p) n)]
    linarith only [min_le_left (dist (F q) n) (ε/2),near',budget,ep]
  obtain ⟨t,ang,large⟩:=a_large_change_of_the_clipped_normal_distance_forces_a_high_curvature_sample_inside_the_specified_closed_normal_cap_on_that_very_path s normal ap (mul_pos cpos kp) γ lip n (ε/2) gap
  exact ⟨γ t,(path_tail s X γ lip t).mono hk,ang.trans_lt (half_lt_self ep),large⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_exterior_large_curvature_seed_realizes_each_prescribed_normal_cap_on_a_short_material_path_at_a_point_of_curvature_comparable_to_the_seed
