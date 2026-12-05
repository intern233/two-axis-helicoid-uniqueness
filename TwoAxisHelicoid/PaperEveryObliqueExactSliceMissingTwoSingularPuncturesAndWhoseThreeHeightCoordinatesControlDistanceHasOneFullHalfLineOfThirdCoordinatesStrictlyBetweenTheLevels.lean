import TwoAxisHelicoid.PaperInEachExactAffineSliceOfTheSecondarySpatialSupportTheComponentContainingAnyMarkCanReachEveryRadiusWithoutPassingAnyNonincidentSingularHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

/-- A real coordinate that goes to signed infinity along a bounded-height
slice has an entire half-line of values through the given mark. The test
plane may be oblique. -/
theorem a_proper_third_coordinate_on_a_bounded_height_slice_missing_both_punctures_has_a_whole_half_line_of_values_on_the_open_slab_support
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let Z:=fun i q=>coordinateToEuclidean (centeredCurvatureDilation s.position (p i) (a i/t i) q)
    let L:=materialSetTrace D.l (fun i=>range (Z i))
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun y:E3=>inner ℝ n y
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀{lo hi x:E3},lo∈S→hi∈S→x∈L→H lo<H x→H x<H hi→
    ∀{m:E3},‖m‖=1→let G:=fun y:E3=>inner ℝ m y
    G lo≠G x→G hi≠G x→∀f:E3→ℝ,Continuous f →
    (∃B:ℝ,∀y:E3,H lo<H y→H y<H hi→G y=G x→‖y‖≤|f y|+B) →
    let E:=f '' {y:E3|y∈L ∧ H lo<H y ∧ H y<H hi ∧ G y=G x}
    Iic (f x)⊆E ∨ Ici (f x)⊆E := by
  classical
  intro o Z L S H loc lo hi x los his xl low high m mu G lower upper f fc proper E
  obtain ⟨K,estimate⟩:=proper
  have reaches(r₁ r₂:ℝ)(left:r₁≤f x)(right:f x≤r₂):r₁∈E ∨ r₂∈E:=by
    by_contra absent
    push Not at absent
    let B:=|r₁|+|r₂|+|K|+‖x‖+1
    have bp:0<B:=by dsimp only [B];positivity
    obtain ⟨W,_,con,xw,within,y,yw,rad⟩:=the_exact_affine_slice_component_through_each_secondary_support_point_reaches_every_radius_while_preserving_its_position_relative_to_all_nonincident_singular_levels D nz wh flat normal p tp tz loc xl mu B bp
    have locW(v:E3)(vw:v∈W):v∈L ∧ H lo<H v ∧ H v<H hi ∧ G v=G x:=by
      obtain ⟨⟨inL,g,sides⟩,_⟩:=within vw
      exact ⟨inL,((sides lo los lower).2).mpr low,((sides hi his upper).1).mpr high,g⟩
    have least:r₁<f y:=by
      by_contra! below
      obtain ⟨z,zw,eq⟩:=con.isPreconnected.intermediate_value yw xw fc.continuousOn (show r₁∈Icc (f y) (f x) from ⟨below,left⟩)
      exact absent.1 ⟨z,locW z zw,eq⟩
    have most:f y<r₂:=by
      by_contra! above
      obtain ⟨z,zw,eq⟩:=con.isPreconnected.intermediate_value xw yw fc.continuousOn (show r₂∈Icc (f x) (f y) from ⟨right,above⟩)
      exact absent.2 ⟨z,locW z zw,eq⟩
    have yr:|f y|≤ |r₁|+|r₂|:=abs_le.mpr ⟨by linarith only [least,neg_abs_le r₁,abs_nonneg r₂],by linarith only [most,le_abs_self r₂,abs_nonneg r₁]⟩
    obtain ⟨_,yl,yh,yy⟩:=locW y yw
    have far:=dist_le_norm_add_norm y x
    rw [rad] at far
    dsimp only [B] at far
    linarith only [far,yr,estimate y yl yh yy,le_abs_self K]
  by_cases l:Iic (f x)⊆E
  · exact Or.inl l
  · obtain ⟨r,le,miss⟩:=Set.not_subset.mp l
    exact Or.inr (fun q ge=>(reaches r q le ge).resolve_left miss)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_proper_third_coordinate_on_a_bounded_height_slice_missing_both_punctures_has_a_whole_half_line_of_values_on_the_open_slab_support
