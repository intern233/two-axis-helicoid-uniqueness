import TwoAxisHelicoid.PaperEveryGenuineSecondarySingularPlaneGivesAUniformOneSidedCurvatureEstimateForAllOriginalSheetsInTheFullConeExteriorToItsUniquePuncture
import TwoAxisHelicoid.PaperOneActualShallowMaterialBarrierQuantitativelyControlsTheTangentialHeightSlopeOfEveryTrueCurvatureBoundedTangentGraphInItsProjectionWindow
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff Manifold unitInterval

/-- On a sufficiently thin cone over a punctured genuine singular plane,
the physical height differential is uniformly small on every unit tangent
vector to every material sheet. -/
theorem every_original_unit_tangent_has_arbitrarily_small_primary_normal_height_component_in_a_sufficiently_thin_cone_over_each_genuine_secondary_singular_plane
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
    let N:=ν ∘ coordinateToEuclidean ∘ s.position
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀ε>0,∃d:ℝ,0<d ∧ d≤1 ∧ ∀z∈S,∀(y:E3),H y=H z→∀r>0,
      8*r<dist (P z) (P y) → ∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,dist (Z i q) y<d*r →
        ∀u:normalReferencePlane (N q),‖u‖=1 → |inner ℝ n (u:E3)|<ε := by
  intro o b Y Z S H P N here ε eps
  obtain ⟨e,ep,e1,cones⟩:=every_true_secondary_singular_plane_controls_all_sheet_curvature_in_a_uniform_cone_exterior_to_its_unique_puncture
    D nz wh flat normal p tp tz here
  let k:=min (min (e/32) (ε/64)) (1/64)
  have kp:0<k:=lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have k1:k≤1/64:=min_le_right _ _
  have ke:k≤e/32:=(min_le_left _ _).trans (min_le_left _ _)
  have ks:k≤ε/64:=(min_le_left _ _).trans (min_le_right _ _)
  let d:=min (e/4) (ε*k/16)
  have dp:0<d:=lt_min (by positivity) (by positivity)
  have de:d≤e/4:=min_le_left _ _
  have ds:d≤ε*k/16:=min_le_right _ _
  refine ⟨d,dp,by linarith,?_⟩
  intro z zs y yh r rp avoid
  let W:=closedBall (P y) (8*r)
  have yc:P y∈W:=mem_closedBall_self (by positivity)
  have star:∀v∈W,∀u:unitInterval,P y+(u:ℝ) • (v-P y)∈W:=by
    intro v vu u
    have eq:P y+((u:ℝ) • (v-P y))=(1-(u:ℝ)) • (P y)+(u:ℝ) • v:=by rw [smul_sub,sub_smul,one_smul];abel
    rw [eq]
    exact (convex_closedBall (P y) (8*r)) yc vu (sub_nonneg.mpr u.property.2) u.property.1 (by ring)
  have sections:=every_compact_star_shaped_piece_of_a_true_secondary_singular_level_avoiding_its_puncture_has_an_actual_transverse_material_section_with_arbitrarily_small_height
    D nz wh flat normal p tp tz here z zs W (isCompact_closedBall _ _) (fun m=>avoid.not_ge m) y yh yc star (d*r) (mul_pos dp rp)
  obtain ⟨nc,nu,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  filter_upwards [sections,cones z zs y yh r rp avoid] with i sec curv
  intro q mark u uu
  have bp:0<b i:=div_pos (D.marks.positive i) (tp i)
  have emb:=centeredCurvatureDilation_closedEmbedding s.closedEmbedding (p i) bp
  have reg(v:s.carrier):RegularImmersionChart (Y i) (chartAt ℂ v):=regular_chart_positive_dilation (s.regular_charts v) bp (s.position (p i))
  have minim(v:s.carrier):coordinateMeanCurvature (Y i ∘ (chartAt ℂ v).symm) ((chartAt ℂ v) v)=0:=
    coordinate_minimal_dilation_translation bp.ne' (s.position (p i)) (s.minimal v)
  have pp(v:s.carrier)(j:ℂ):inner ℝ (coordinateToEuclidean (fderiv ℝ (Y i ∘ (chartAt ℂ v).symm) ((chartAt ℂ v) v) j)) (N v)=0:=by
    let f:=s.position ∘ (chartAt ℂ v).symm
    have sf:=((s.regular_charts v) _ ((chartAt ℂ v).map_source (mem_chart_source ℂ v))).1
    have der:fderiv ℝ (Y i ∘ (chartAt ℂ v).symm) ((chartAt ℂ v) v)=b i • fderiv ℝ f ((chartAt ℂ v) v):=
      (((sf.differentiableAt (by simp)).hasFDerivAt.sub_const (s.position (p i))).const_smul (b i)).fderiv
    rw [der,smul_apply,map_smul,real_inner_smul_left]
    exact mul_eq_zero_of_right _ (orth v j)
  let t0:=k*r
  have tpos:0<t0:=mul_pos kp rp
  have move:8*t0≤e*r/2:=by dsimp only [t0];nlinarith only [mul_le_mul_of_nonneg_right ke rp.le,mul_pos ep rp]
  have dsmall:d*r≤e*r/4:=by linarith only [mul_le_mul_of_nonneg_right de rp.le]
  have ctr:∀v:s.carrier,dist (Z i v) (Z i q)≤e*r/2→surfaceCurvatureScale (Y i) v≤1/r:=by
    intro v vt
    exact curv v ((dist_triangle _ _ _).trans_lt (by linarith only [vt,mark,dsmall,mul_pos ep rp]))
  have scaledRadius:4*(1/r)*(2*t0)=8*k:=by dsimp only [t0];field_simp [rp.ne'];ring
  obtain ⟨G⟩:=minimal_curvature_ball_uniform_tangent_graph (Y:=Y i) emb reg minim (N:=N) nc nu pp q
    (show 0≤1/r by positivity) (show 0<2*t0 by positivity) (R:=e*r/2) (by linarith only [move])
    (by rw [scaledRadius];linarith only [k1]) ctr
  have guard(v)(hv:v∈ball (0:normalReferencePlane (N q)) (2*t0)):P (Z i (G.parameter v))∈interior W:=by
    apply ball_subset_interior_closedBall
    have travel:=G.travel v hv
    change dist (Z i (G.parameter v)) (Z i q)≤4*‖v‖ at travel
    have tr:=dist_triangle (Z i (G.parameter v)) (Z i q) y
    have norm:dist (P (Z i (G.parameter v))) (P y)≤dist (Z i (G.parameter v)) y:=by
      rw [dist_eq_norm,dist_eq_norm,←map_sub];exact (concentrationPlaneProjection_properties flat.1).2.2.1 _
    exact mem_ball.mpr (by linarith only [norm,tr,travel,mem_ball_zero_iff.mp hv,mark,dsmall,move,mul_le_mul_of_nonneg_right e1 rp.le,rp])
  have slope:=one_shallow_material_section_bounds_every_tangential_height_slope_of_a_true_curvature_bounded_graph
    (Y:=Y i) emb.isEmbedding reg nu pp (by positivity) G flat.1 (H z) (isCompact_closedBall (P y) (8*r)) (mul_pos dp rp) sec guard
  have nv:‖t0 • u‖=t0:=by rw [norm_smul,Real.norm_of_nonneg tpos.le,uu,mul_one]
  have slope':=slope (t0 • u) (mem_ball_zero_iff.mpr (nv.trans_lt (by linarith)))
  change |inner ℝ n ((t0 • u:normalReferencePlane (N q)):E3)|≤|H (Z i q)-H z|+d*r+8*(1/r)*‖t0 • u‖^2 at slope'
  rw [Submodule.coe_smul_of_tower,real_inner_smul_right,abs_mul,abs_of_pos tpos,nv] at slope'
  have markh:|H (Z i q)-H z|<d*r:=by
    rw [←yh]
    change |inner ℝ n (Z i q)-inner ℝ n y|<_
    rw [←inner_sub_right]
    exact ((abs_real_inner_le_norm _ _).trans_eq (by rw [flat.1,one_mul,dist_eq_norm])).trans_lt mark
  have er:8*(1/r)*t0^2=(8*k)*t0:=by dsimp only [t0];field_simp [rp.ne']
  rw [er] at slope'
  have tol:2*(d*r)≤(ε/8)*t0:=by dsimp only [t0];nlinarith only [mul_le_mul_of_nonneg_right ds rp.le]
  have bend:(8*k)*t0≤(ε/8)*t0:=mul_le_mul_of_nonneg_right (by linarith only [ks]) tpos.le
  have scaled:t0*|inner ℝ n (u:E3)|<t0*ε:=by nlinarith only [slope',markh,tol,bend,mul_pos eps tpos]
  exact (mul_lt_mul_iff_right₀ tpos).mp scaled
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_unit_tangent_has_arbitrarily_small_primary_normal_height_component_in_a_sufficiently_thin_cone_over_each_genuine_secondary_singular_plane
