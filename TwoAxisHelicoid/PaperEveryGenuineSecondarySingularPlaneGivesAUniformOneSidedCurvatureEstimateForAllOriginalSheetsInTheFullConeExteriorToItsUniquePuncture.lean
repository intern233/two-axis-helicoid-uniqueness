import TwoAxisHelicoid.PaperACompactTopologicalProjectionSectionAtAnyMovingSpatialOriginGivesAllSheetOneSidedCurvatureControlOnARelativeBallUsingGenuineTransverseDiskCuts
import TwoAxisHelicoid.PaperDilatedDiskCutWindow
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff Manifold unitInterval

/-- Every punctured genuine singular level gives relative all-sheet
curvature control, with one absolute aperture. Only the distance to
the projection of its own singular point limits the radius. -/
theorem every_true_secondary_singular_plane_controls_all_sheet_curvature_in_a_uniform_cone_exterior_to_its_unique_puncture
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
    let Z:=fun i q=>coordinateToEuclidean (Y i q)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun y:E3=>inner ℝ n y
    let P:=concentrationPlaneProjection flat.1
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∃e:ℝ,0<e ∧ e≤1 ∧ ∀z∈S,∀(y:E3),H y=H z→∀r>0,
      8*r<dist (P z) (P y) → ∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,dist (Z i q) y<e*r →
        surfaceCurvatureScale (Y i) q≤1/r := by
  intro o b Y Z S H P here
  let cm:OneSidedEmbeddedMinimalDiskEstimate:=paper_unconditional_one_sided_disk_estimate
  let e:=min cm.choose 1/8
  have ep:0<e:=div_pos (lt_min cm.choose_spec.1 zero_lt_one) (by norm_num)
  refine ⟨e,ep,by dsimp only [e];linarith only [min_le_right cm.choose 1],?_⟩
  intro z zs y yh r rp avoid
  let W:=closedBall (P y) (8*r)
  have yc:P y∈W:=mem_closedBall_self (by positivity)
  have star:∀v∈W,∀u:unitInterval,P y+(u:ℝ) • (v-P y)∈W:=by
    intro v vu u
    have eq:P y+((u:ℝ) • (v-P y))=(1-(u:ℝ)) • (P y)+(u:ℝ) • v:=by rw [smul_sub,sub_smul,one_smul];abel
    rw [eq]
    exact (convex_closedBall (P y) (8*r)) yc vu (sub_nonneg.mpr u.property.2) u.property.1 (by ring)
  have sections:=every_compact_star_shaped_piece_of_a_true_secondary_singular_level_avoiding_its_puncture_has_an_actual_transverse_material_section_with_arbitrarily_small_height
    D nz wh flat normal p tp tz here z zs W (isCompact_closedBall _ _) (fun m=>avoid.not_ge m) y yh yc star (e*r) (mul_pos ep rp)
  let v:=fun i=>b i • coordinateToEuclidean (s.position (p i))
  have tv(i):t i • v i=o i:=by dsimp only [o,v,b];rw [smul_smul,show t i*(a i/t i)=a i by field_simp [(tp i).ne']]
  obtain ⟨B,_,cuts⟩:=paper_dilated_transverse_disk_cuts_in_every_window s
  have az:=D.marks.shrinks.mono_left D.finer
  have shr:Tendsto (fun i=>a i*B+t i*(4*r+‖y‖)) (D.l:Filter ℕ) (𝓝 0):=by
    simpa only [zero_mul,add_zero] using (az.mul_const B).add (tz.mul_const (4*r+‖y‖))
  have pos:=norm_pos_iff.mpr nz
  filter_upwards [sections,here.norm.eventually_const_lt (half_lt_self pos),shr.eventually_lt_const (half_pos pos)] with i sec far room
  let Xi:=fun q=>b i • s.position q
  let U:=coordinateToEuclidean ∘ Xi
  have bp:0<b i:=div_pos (D.marks.positive i) (tp i)
  have same(q:s.carrier):U q-v i=Z i q:=by
    dsimp only [U,Xi,Function.comp_apply,Z,Y,centeredCurvatureDilation,v]
    rw [map_smul,map_smul,map_sub,smul_sub]
  have origin:b i*B+4*r+‖y‖≤‖v i‖:=by
    apply le_of_lt
    apply (mul_lt_mul_iff_right₀ (tp i)).mp
    have sz:‖o i‖=t i*‖v i‖:=by rw [←tv,norm_smul,Real.norm_of_nonneg (tp i).le]
    rw [sz] at far
    have rel:t i*(b i*B+4*r+‖y‖)=a i*B+t i*(4*r+‖y‖):=by
      dsimp only [b];field_simp [(tp i).ne'];ring
    linarith only [rel,room,far]
  have ac:∀d∈ball (y+v i) r,∃R∈Ioo (2*r) (3*r),regularDiskCutAt Xi d R:=by
    intro d close
    have tr:=dist_triangle (v i) (y+v i) d
    have ident:dist (v i) (y+v i)=‖y‖:=by rw [dist_comm];simp [dist_eq_norm]
    rw [ident,dist_comm (y+v i) d] at tr
    have sep:=norm_sub_norm_le (v i) d
    rw [←dist_eq_norm] at sep
    obtain ⟨R,rs,h⟩:=cuts (b i) bp d (2*r) (3*r) (by positivity) (by linarith) (by linarith only [origin,tr,mem_ball.mp close,sep])
    refine ⟨R,rs,?_⟩
    unfold regularDiskCutAt
    dsimp only
    rw [show coordinateToEuclidean ∘ Xi=(fun q=>b i • (coordinateToEuclidean ∘ s.position) q) by funext q;exact map_smul _ _ _]
    exact h
  have emb:IsClosedEmbedding Xi:=(Homeomorph.smulOfNeZero (b i) bp.ne').isClosedEmbedding.comp s.closedEmbedding
  have reg(q:s.carrier):RegularImmersionChart Xi (chartAt ℂ q):=by
    simpa only [Xi,sub_zero] using regular_chart_positive_dilation (s.regular_charts q) bp 0
  have minim(q:s.carrier):coordinateMeanCurvature (Xi ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0:=by
    simpa only [Xi,Function.comp_def,sub_zero] using coordinate_minimal_dilation_translation bp.ne' 0 (s.minimal q)
  intro q near
  have estimate:=a_compact_actual_projection_section_controls_the_curvature_of_every_nearby_sheet_at_any_moving_origin cm emb reg minim (v i) y n flat.1 rp ac
  have δeq:min cm.choose 1*r/8=e*r:=by dsimp only [e];ring
  have funEq:(fun q=>U q-v i)=Z i:=funext same
  change (∃F:C(W,s.carrier),∀u:W,P ((fun q=>U q-v i) (F u))=u.val ∧
    |H ((fun q=>U q-v i) (F u))-H y| < min cm.choose 1*r/8 ∧
    F u∈OriginalProjectionChartRegion (P ∘ (fun q=>U q-v i))) →
    ∀q:s.carrier,dist ((fun q=>U q-v i) q) y < min cm.choose 1*r/8 → surfaceCurvatureScale Xi q≤1/r at estimate
  rw [funEq,δeq,yh] at estimate
  have bound:=estimate sec q near
  have scaled:surfaceCurvatureScale Xi q=surfaceCurvatureScale s.position q/b i:=by
    simpa only [Xi,surfaceCurvatureScale,sub_zero] using minimal_chart_curvature_scale_positive_dilation
      (s.regular_charts q) ((chartAt ℂ q).map_source (mem_chart_source ℂ q)) (s.minimal q) bp 0
  rw [scaled] at bound
  simpa only [Y,centeredCurvatureDilation_curvature s.regular_charts s.minimal (p i) q bp] using bound
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_true_secondary_singular_plane_controls_all_sheet_curvature_in_a_uniform_cone_exterior_to_its_unique_puncture
