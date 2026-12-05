import TwoAxisHelicoid.PaperEveryNonplanarCenteredLimitDiskFillsAnIntervalOfExactOriginalAffineHeightsInTheVerySameMaterialComponentOfAnyPrescribedSpatialNeighborhood
import TwoAxisHelicoid.PaperAllRectifiableOriginalPathsOfBoundedSecondaryLengthAvoidingTheActualCurvatureConcentrationsOfAnyOffOriginIntermediateZoomRetainTheirIdealAngle
import TwoAxisHelicoid.PaperEveryGenuinePlanarGermOnAnIntermediateFirstMergerZoomLiesAtTheExactHeightOfATrueCurvatureSingularityWithoutAnyPriorRestrictionOnTheNormalOfTheGerm
import TwoAxisHelicoid.PaperEveryMaterialSequenceWhoseTranslatedSecondaryPositionsConvergeToARegularPointHasATrueCenteredLimitDiskThroughTheSameMarkedSequence
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- A material sequence with a specified ideal label at a regular-height point carries that same label to both sides in every affine direction. The exact interval and the spatial component are chosen before the ideal window. -/
theorem FirstMergerRawBlowdown.each_original_ideal_label_at_a_regular_gap_material_point_extends_through_a_whole_interval_of_exact_affine_heights_on_its_own_component_in_each_small_spatial_neighborhood
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){S:ChartedSpace ℂ s.image}(hS:IsComplexStructureOf s.image N S)
    (j:s.carrier≃ₜs.image)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph s.image ℂ){r₀ R₀:ℝ}(rpos:0<r₀)
    (ad:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω s.image)
    (target:d.target={z:ℂ|r₀<‖z‖ ∧ ‖z‖<R₀})
    (core:IsCompact d.sourceᶜ)(lim:Tendsto (fun p:s.image=>‖d p‖) (cocompact s.image) (𝓝 r₀))
    {m w:E3}(flat:IsFlatBlowdownPlane D.atlas m 0)(nz:w≠0)(level:inner ℝ w m=0)
    (p q:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let c:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Z:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (p i) (b i) v)
    let S:=ActualSecondaryCurvatureConcentrations s a t c (D.l:Filter ℕ)
    let H:=fun x:E3=>inner ℝ m x
    Tendsto c (D.l:Filter ℕ) (𝓝 w) → Tendsto (fun i=>t i*surfaceCurvatureScale (fun y=>a i • s.position y) (p i)) (D.l:Filter ℕ) atTop →
    ∀{x:E3},H x∉H '' S → Tendsto (fun i=>Z i (q i)) (D.l:Filter ℕ) (𝓝 x) →
    ∀{v:ℂ},Tendsto (fun i=>d (j (q i))) (D.l:Filter ℕ) (𝓝 v) → ∀{n:E3},‖n‖=1 →
    ∀{U:Set E3},U∈𝓝 x → ∃B∈𝓝 x,B⊆U ∧ ∃δ>0,∀V∈𝓝 v,∀ᶠ i in (D.l:Filter ℕ),
      ∀h∈ball (inner ℝ n x) δ,∃y∈connectedComponentIn ((Z i) ⁻¹' B) (q i),
        inner ℝ n (Z i y)=h ∧ j y∈d.source ∧ d (j y)∈V :=by
  intro c b Z S H here large x gap hit v label n unit U Ux
  have bp(i:ℕ):0<b i:=div_pos (D.marks.positive i) (tp i)
  have free:x∉S:=fun bad=>gap ⟨x,bad,rfl⟩
  obtain ⟨Q,cen,mark⟩:=at_any_point_outside_the_true_secondary_curvature_set_every_convergent_marked_sequence_yields_a_centered_original_analytic_limit_disk_with_the_same_centers s p q D.l a t D.marks.positive tp free hit
  have no:¬HasCenteredOriginalFlatGerm s p b D.l n (inner ℝ n x) x:=by
    intro germ
    obtain ⟨z,zs,eq⟩:=every_genuine_planar_germ_of_any_orientation_at_an_intermediate_first_merger_zoom_has_a_true_curvature_singularity_at_its_exact_primary_normal_height D nz level flat normal p tp tz here large unit germ
    exact gap ⟨z,zs,eq⟩
  have no':¬HasCenteredOriginalFlatGerm s p b D.l n (inner ℝ n (coordinateToEuclidean (Q.position 0))) (coordinateToEuclidean (Q.position 0)):=by rwa [cen]
  let Y:=fun i (v:s.carrier)=>(t i)⁻¹ • (a i • coordinateToEuclidean (s.position v)-c i)
  have eq(i:ℕ):Y i=Z i:=by
    funext z
    dsimp only [Z,Y,b,c,centeredCurvatureDilation]
    rw [map_smul,map_sub,←smul_sub,smul_smul,div_eq_inv_mul]
  obtain ⟨D₀,dp,small⟩:=all_regular_secondary_ball_components_at_an_off_origin_primary_core_retain_their_original_ideal_angle s rfl j jp normal hS d ad core rpos target lim D.l a t c D.marks.positive tp (D.marks.shrinks.mono_left D.finer) tz nz here free
  obtain ⟨R,Rp,RU⟩:=Metric.mem_nhds_iff.mp Ux
  let ρ:=min D₀ (R/4)
  have ρp:0<ρ:=lt_min dp (by positivity)
  have cap:2*ρ≤R:=by linarith only [show ρ≤R/4 from min_le_right _ _,Rp]
  let B:=ball x (2*ρ)
  have Bx:B∈𝓝 x:=ball_mem_nhds x (by positivity)
  obtain ⟨δ,δp,fill⟩:=a_nonconstant_affine_height_germ_of_a_true_centered_disk_fills_all_nearby_exact_original_heights_in_the_very_same_material_component_of_every_spatial_neighborhood Q bp n no' (cen.symm ▸ Bx)
  rw [cen] at fill
  refine ⟨B,Bx,(ball_subset_ball cap).trans RU,δ,δp,?_⟩
  intro V near
  obtain ⟨η,ηp,inside⟩:=Metric.mem_nhds_iff.mp near
  filter_upwards [fill,mark,small ρ ρp (min_le_left _ _) (η/2) (half_pos ηp),Metric.tendsto_nhds.mp hit ρ ρp,Metric.tendsto_nhds.mp label (η/2) (half_pos ηp)] with i widths mark orig close outer h hh
  obtain ⟨y,path,hgt⟩:=widths h hh
  rw [mark] at path
  have close':dist (Y i (q i)) x<ρ:=by rw [eq];exact close
  have reach:y∈connectedComponentIn ((Y i) ⁻¹' B) (q i):=by rw [eq];exact path
  obtain ⟨src,inside'⟩:=orig (q i) close' y reach
  exact ⟨y,path,hgt,src,inside (mem_ball.mpr ((dist_triangle (d (j y)) (d (j (q i))) v).trans_lt (by linarith only [inside',outer])))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.each_original_ideal_label_at_a_regular_gap_material_point_extends_through_a_whole_interval_of_exact_affine_heights_on_its_own_component_in_each_small_spatial_neighborhood
