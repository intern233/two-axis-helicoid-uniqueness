import TwoAxisHelicoid.PaperInEachExactAffineSliceOfTheSecondarySpatialSupportTheComponentContainingAnyMarkCanReachEveryRadiusWithoutPassingAnyNonincidentSingularHeight
import TwoAxisHelicoid.PaperUniformEndTransversalityMakesEveryRemoteSectionNormalToItsProjectionPlaneAConnectedSingleGraph
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

/-- In any horizontal orthonormal coordinates, take the vertical slice through
an interior spatial mark. If it misses both punctures, the true support strictly
between the two singular planes projects onto an entire half-line of that slice,
starting at the original mark. Neither endpoint singularity can supply any of
these projected points. -/
theorem the_true_support_strictly_between_two_secondary_singular_planes_contains_in_every_vertical_cut_missing_both_punctures_an_entire_projected_half_line_through_each_of_its_material_points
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
    ∀A:ℂ≃ₗᵢ[ℝ]ℂ,let F:=fun y=>A (concentrationPlaneProjection flat.1 y)
    (F lo).im≠(F x).im→(F hi).im≠(F x).im→
    let E:=(fun y:E3=>(F y).re) '' {y:E3|y∈L ∧ H lo<H y ∧ H y<H hi ∧ (F y).im=(F x).im}
    Iic (F x).re⊆E ∨ Ici (F x).re⊆E := by
  classical
  intro o Z L S H loc lo hi x los his xl low high A F lower upper E
  let P:=concentrationPlaneProjection flat.1
  let J:=concentrationPlaneInclusion flat.1
  let m:=J (A.symm Complex.I)
  have mu:‖m‖=1:=by change ‖J _‖=1;rw [(concentrationPlaneProjection_properties flat.1).2.2.2,A.symm.norm_map,Complex.norm_I]
  let G:=fun y:E3=>inner ℝ m y
  have component(y:E3):G y=(F y).im:=by
    dsimp only [G,m,F,J]
    rw [real_inner_comm y (concentrationPlaneInclusion flat.1 _),projected_physical_inner_height,←A.inner_map_map,A.apply_symm_apply,Complex.inner]
    simp
  have estimate(y:E3):‖y‖≤ |(F y).re|+|(F y).im|+|H y|:=by
    have ident:J (P y)=y-H y • n:=by
      change (((normalReferencePlaneCoordinates flat.1) ((normalReferencePlaneCoordinates flat.1).symm ((normalReferencePlane n).orthogonalProjectionOnto y)):normalReferencePlane n):E3)=_
      rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection flat.1,fixedNormalProjection_apply]
      change y-inner ℝ y n • n=y-inner ℝ n y • n
      rw [real_inner_comm n y]
    have tri:=norm_add_le (J (P y)) (H y • n)
    rw [ident,sub_add_cancel] at tri
    rw [←ident,(concentrationPlaneProjection_properties flat.1).2.2.2,norm_smul,flat.1,mul_one,Real.norm_eq_abs] at tri
    have bound:=Complex.norm_le_abs_re_add_abs_im (F y)
    change ‖A (P y)‖≤_ at bound
    rw [A.norm_map] at bound
    linarith only [tri,bound]
  have reaches(r₁ r₂:ℝ)(left:r₁≤(F x).re)(right:(F x).re≤r₂):r₁∈E ∨ r₂∈E:=by
    by_contra absent
    push Not at absent
    let B:=|r₁|+|r₂|+|(F x).im|+|H lo|+|H hi|+‖x‖+1
    have bp:0<B:=by dsimp only [B];positivity
    obtain ⟨W,_,con,xw,within,y,yw,rad⟩:=the_exact_affine_slice_component_through_each_secondary_support_point_reaches_every_radius_while_preserving_its_position_relative_to_all_nonincident_singular_levels D nz wh flat normal p tp tz loc xl mu B bp
    have locW(v:E3)(vw:v∈W):v∈L ∧ H lo<H v ∧ H v<H hi ∧ (F v).im=(F x).im:=by
      obtain ⟨⟨inL,heights,sides⟩,_⟩:=within vw
      have lm:G lo≠G x:=by simpa only [component] using lower
      have hm:G hi≠G x:=by simpa only [component] using upper
      exact ⟨inL,((sides lo los lm).2).mpr low,((sides hi his hm).1).mpr high,(component v).symm.trans (heights.trans (component x))⟩
    let RealPart:=fun v:E3=>(F v).re
    have cont:ContinuousOn RealPart W:=(Complex.continuous_re.comp (A.continuous.comp P.continuous)).continuousOn
    have least:r₁<RealPart y:=by
      by_contra! below
      obtain ⟨v,vw,eq⟩:=con.isPreconnected.intermediate_value yw xw cont (show r₁∈Icc (RealPart y) (RealPart x) from ⟨below,left⟩)
      exact absent.1 ⟨v,locW v vw,eq⟩
    have most:RealPart y<r₂:=by
      by_contra! above
      obtain ⟨v,vw,eq⟩:=con.isPreconnected.intermediate_value xw yw cont (show r₂∈Icc (RealPart x) (RealPart y) from ⟨right,above⟩)
      exact absent.2 ⟨v,locW v vw,eq⟩
    have yr:|(F y).re|≤ |r₁|+|r₂|:=abs_le.mpr ⟨by linarith only [least,neg_abs_le r₁,abs_nonneg r₂],by linarith only [most,le_abs_self r₂,abs_nonneg r₁]⟩
    obtain ⟨_,yl,yh,yy⟩:=locW y yw
    have yh':|H y|≤ |H lo|+|H hi|:=abs_le.mpr ⟨by linarith only [yl,neg_abs_le (H lo),abs_nonneg (H hi)],by linarith only [yh,le_abs_self (H hi),abs_nonneg (H lo)]⟩
    have yn:=estimate y
    rw [yy] at yn
    have far:=dist_le_norm_add_norm y x
    rw [rad] at far
    dsimp only [B,RealPart] at far least most yr
    linarith only [far,yn,yh',yr]
  by_cases l:Iic (F x).re⊆E
  · exact Or.inl l
  · obtain ⟨r,le,miss⟩:=Set.not_subset.mp l
    exact Or.inr (fun q ge=>(reaches r q le ge).resolve_left miss)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_support_strictly_between_two_secondary_singular_planes_contains_in_every_vertical_cut_missing_both_punctures_an_entire_projected_half_line_through_each_of_its_material_points
