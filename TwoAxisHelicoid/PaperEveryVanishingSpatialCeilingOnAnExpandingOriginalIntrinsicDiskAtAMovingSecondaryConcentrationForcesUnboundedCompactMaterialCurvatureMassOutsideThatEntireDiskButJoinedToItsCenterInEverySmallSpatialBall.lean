import TwoAxisHelicoid.PaperEachMovingSecondaryCurvatureConcentrationAtTheTrueOriginOfAnExactCenterNormalizationCarriesDefiniteActualMassInEveryPositiveHeightBandAttachedToThatSameMarkInsideTheCorrespondingSpatialBall
import TwoAxisHelicoid.PaperDefiniteOriginalCurvatureMassInCompactBandsAtEveryFixedPositiveFractionOfAPhysicalHeightWindowForcesUnboundedMassOnCompactMaterialSubsetsOfTheSameWindow
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle MeasureTheory InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem a_vanishing_spatial_ceiling_on_an_expanding_original_intrinsic_disk_centered_at_a_genuine_moving_secondary_concentration_forces_unbounded_curvature_mass_outside_the_entire_disk_but_joined_to_its_center_in_every_small_spatial_ball
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)(p:ℕ→s.carrier)(c G:ℕ→ℝ)
    (cg:Tendsto c (D.l:Filter ℕ) atTop)(gg:Tendsto G (D.l:Filter ℕ) atTop):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let Z:=fun i (z:s.carrier)=>c i • (X i z-X i (p i))
    Tendsto (fun i=>X i (p i)) (D.l:Filter ℕ) (𝓝 w)→
    (0:E3)∈ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) (fun i=>X i (p i)) (D.l:Filter ℕ)→
    (∀ᶠ i in (D.l:Filter ℕ),∀z:s.carrier,
      riemannianEDistOf s.physicalInducedMetric (p i) z<ENNReal.ofReal ((G i/c i)/a i)→inner ℝ (Z i z) n<(G i)⁻¹)→
    ∀R>0,∀H:ℝ,∀ᶠ i in (D.l:Filter ℕ),∃B:Set s.carrier,IsCompact B ∧
      (∀z∈B,JoinedIn ((Z i) ⁻¹' ball 0 R) (p i) z ∧ (G i)⁻¹< inner ℝ (Z i z) n ∧
        ENNReal.ofReal ((G i/c i)/a i)≤riemannianEDistOf s.physicalInducedMetric (p i) z) ∧
      H≤∫ z in B,-2*surfaceGaussianCurvature s.physicalInducedMetric z ∂s.physicalRiemannianArea:=by
  intro X Z pw hit cap R rp
  obtain ⟨K,kp,rows⟩:=if_the_origin_is_a_genuine_secondary_curvature_concentration_at_a_moving_original_mark_near_a_first_merger_column_every_fixed_positive_height_band_carries_definite_compact_material_curvature_mass_joined_to_the_same_mark_in_a_proportional_spatial_ball
  obtain ⟨e,ep,bands⟩:=rows D nz wh flat normal p c pw cg hit
  let δ:=R/K
  have dp:0<δ:=div_pos rp kp
  have radius:K*δ=R:=by dsimp only [δ];field_simp
  let P:=fun i (z:s.carrier)=>JoinedIn ((Z i) ⁻¹' ball 0 R) (p i) z ∧ (G i)⁻¹< inner ℝ (Z i z) n ∧
        ENNReal.ofReal ((G i/c i)/a i)≤riemannianEDistOf s.physicalInducedMetric (p i) z
  let h:=fun i (z:s.carrier)=>inner ℝ (Z i z) n/δ
  apply definite_original_curvature_mass_in_disjoint_geometrically_shrinking_material_height_bands_of_the_same_window_forces_unbounded_compact_curvature_mass_in_that_window s (D.l:Filter ℕ) h P ep
  intro b bp small
  have height:0<δ*b/8:=by positivity
  have vanish:Tendsto (fun i=>(G i)⁻¹) (D.l:Filter ℕ) (𝓝 0):=tendsto_inv_atTop_zero.comp gg
  filter_upwards [bands (δ*b) (mul_pos dp bp),cap,vanish.eventually_lt_const height] with i ⟨B,bc,all,mass⟩ roof low
  refine ⟨B,bc,?_,mass⟩
  intro z bz
  obtain ⟨join,lo,hi⟩:=all z bz
  have below:K*(δ*b)≤R:=by rw [←mul_assoc,radius];simpa only [mul_one] using mul_le_mul_of_nonneg_left small rp.le
  have up:0<δ*b:=mul_pos dp bp
  have esc:(G i)⁻¹< inner ℝ (Z i z) n:=low.trans lo
  have d:=le_of_not_gt (fun x=>((roof z x).trans esc).false)
  refine ⟨⟨join.mono (fun v hv=>ball_subset_ball below hv),esc,d⟩,?_,?_⟩
  · change b/8 < inner ℝ (Z i z) n/δ
    exact (lt_div_iff₀ dp).mpr (by linarith only [lo])
  · change inner ℝ (Z i z) n/δ<4*b
    exact (div_lt_iff₀ dp).mpr (by linarith only [hi])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_vanishing_spatial_ceiling_on_an_expanding_original_intrinsic_disk_centered_at_a_genuine_moving_secondary_concentration_forces_unbounded_curvature_mass_outside_the_entire_disk_but_joined_to_its_center_in_every_small_spatial_ball
