import TwoAxisHelicoid.PaperEveryObliqueExactSliceMissingTwoSingularPuncturesAndWhoseThreeHeightCoordinatesControlDistanceHasOneFullHalfLineOfThirdCoordinatesStrictlyBetweenTheLevels
import TwoAxisHelicoid.PaperUniformEndTransversalityMakesEveryRemoteSectionNormalToItsProjectionPlaneAConnectedSingleGraph
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

/-- A small tilt of the testing plane avoids both singular points. The
projected support in every arbitrarily narrow strip about the original
vertical cut still has all real coordinates of an entire half-line. -/
theorem in_every_arbitrarily_thin_vertical_strip_through_a_mark_between_two_singular_levels_the_slab_support_realizes_all_real_coordinates_of_one_entire_half_line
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
    ∀ε>0,let E:=(fun y:E3=>(F y).re) '' {y:E3|y∈L ∧ H lo<H y ∧ H y<H hi ∧ |(F y).im-(F x).im|<ε}
    Iic (F x).re⊆E ∨ Ici (F x).re⊆E := by
  classical
  intro o Z L S H loc lo hi x los his xl low high A F ε ep E
  let P:=concentrationPlaneProjection flat.1
  let J:=concentrationPlaneInclusion flat.1
  let u:=J (A.symm Complex.I)
  have uu:‖u‖=1:=by change ‖J _‖=1;rw [(concentrationPlaneProjection_properties flat.1).2.2.2,A.symm.norm_map,Complex.norm_I]
  let G0:=fun y:E3=>inner ℝ u y
  have component(y:E3):G0 y=(F y).im:=by
    dsimp only [G0,u,F,J]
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
  let width:=H hi-H lo
  have wp:0<width:=sub_pos.mpr (low.trans high)
  let bad:=fun z:E3=>((F x).im-(F z).im)/(H z-H x)
  have banned:({bad lo,bad hi}:Set ℝ).Countable:=Set.toFinite _ |>.countable
  obtain ⟨k,free,room⟩:=(banned.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr (div_pos ep wp))
  have kp:0<k:=room.1
  have small:k*width<ε:=(lt_div_iff₀ wp).mp room.2
  let v:=u+k • n
  have ortho:inner ℝ u n=0:=(normalReferencePlane_mem _ _).mp (normalReferencePlaneCoordinates flat.1 _).property
  have nonzero:v≠0:=by
    intro zero
    have val:inner ℝ v n=k:=by dsimp only [v];rw [inner_add_left,ortho,zero_add,real_inner_smul_left,real_inner_self_eq_norm_sq,flat.1,one_pow,mul_one]
    rw [zero,inner_zero_left] at val
    exact kp.ne' val.symm
  let m:=‖v‖⁻¹ • v
  have mu:‖m‖=1:=by dsimp only [m];rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr nonzero)]
  let G:=fun y:E3=>inner ℝ m y
  have tilt(y:E3):G y=‖v‖⁻¹*((F y).im+k*H y):=by
    change inner ℝ (‖v‖⁻¹ • (u+k • n)) y=_
    rw [real_inner_smul_left,inner_add_left,real_inner_smul_left]
    rw [show inner ℝ u y=(F y).im from component y]
  have same(y:E3)(eq:G y=G x):(F y).im+k*H y=(F x).im+k*H x:=mul_left_cancel₀ (inv_ne_zero (norm_ne_zero_iff.mpr nonzero)) (by simpa only [tilt] using eq)
  have misses(z:E3)(hz:H z≠H x)(f:k≠bad z):G z≠G x:=by
    intro hit
    apply f
    apply (eq_div_iff (sub_ne_zero.mpr hz)).mpr
    linarith only [same z hit, mul_sub k (H z) (H x)]
  have loMiss:G lo≠G x:=misses lo low.ne (fun eq=>free (Or.inl eq))
  have hiMiss:G hi≠G x:=misses hi high.ne' (fun eq=>free (Or.inr eq))
  have narrow(y:E3)(yl:H lo<H y)(yh:H y<H hi)(eq:G y=G x):|(F y).im-(F x).im|<ε:=by
    have rel:(F y).im-(F x).im=k*(H x-H y):=by linarith only [same y eq,mul_sub k (H x) (H y)]
    have hb:|H x-H y|≤width:=abs_le.mpr ⟨by dsimp only [width];linarith only [low,yh],by dsimp only [width];linarith only [high,yl]⟩
    rw [rel,abs_mul,abs_of_pos kp]
    exact (mul_le_mul_of_nonneg_left hb kp.le).trans_lt small
  let K:=|(F x).im|+ε+|H lo|+|H hi|
  have bd(y:E3)(yl:H lo<H y)(yh:H y<H hi)(eq:G y=G x):‖y‖≤|(F y).re|+K:=by
    have cy:=narrow y yl yh eq
    have cy':|(F y).im|≤|(F y).im-(F x).im|+|(F x).im|:=by simpa only [sub_add_cancel] using abs_add_le ((F y).im-(F x).im) (F x).im
    have hy:|H y|≤ |H lo|+|H hi|:=abs_le.mpr ⟨by linarith only [yl,neg_abs_le (H lo),abs_nonneg (H hi)],by linarith only [yh,le_abs_self (H hi),abs_nonneg (H lo)]⟩
    dsimp only [K];linarith only [estimate y,cy,cy',hy]
  have raw:=a_proper_third_coordinate_on_a_bounded_height_slice_missing_both_punctures_has_a_whole_half_line_of_values_on_the_open_slab_support D nz wh flat normal p tp tz loc los his xl low high mu loMiss hiMiss (fun y=>(F y).re) (Complex.continuous_re.comp (A.continuous.comp P.continuous)) ⟨K,bd⟩
  have inc:(fun y:E3=>(F y).re) '' {y:E3|y∈L ∧ H lo<H y ∧ H y<H hi ∧ G y=G x}⊆E:=by
    rintro _ ⟨y,⟨inside,yl,yh,eq⟩,rfl⟩
    exact ⟨y,⟨inside,yl,yh,narrow y yl yh eq⟩,rfl⟩
  exact raw.imp (fun h=>h.trans inc) (fun h=>h.trans inc)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.in_every_arbitrarily_thin_vertical_strip_through_a_mark_between_two_singular_levels_the_slab_support_realizes_all_real_coordinates_of_one_entire_half_line
