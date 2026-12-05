import TwoAxisHelicoid.PaperEveryGenuinePlanarGermOnAnIntermediateFirstMergerZoomLiesAtTheExactHeightOfATrueCurvatureSingularityWithoutAnyPriorRestrictionOnTheNormalOfTheGerm
import TwoAxisHelicoid.PaperVanishingCurvatureOnJustTheSeedComponentOfOneGenuineSecondaryMaterialBallForcesALocalPlaneOnTheCenteredLimitDiskThroughThatVerySeed
import TwoAxisHelicoid.PaperAllRectifiableOriginalPathsOfBoundedSecondaryLengthAvoidingTheActualCurvatureConcentrationsOfAnyOffOriginIntermediateZoomRetainTheirIdealAngle
import TwoAxisHelicoid.PaperEveryMaterialSequenceWhoseTranslatedSecondaryPositionsConvergeToARegularPointHasATrueCenteredLimitDiskThroughTheSameMarkedSequence
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

theorem each_seed_component_of_a_regular_height_gap_point_in_every_secondary_ball_retains_strictly_positive_original_curvature
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let b:=fun i=>a i/t i
    let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
    let κ:=fun i=>surfaceCurvatureScale (fun w=>a i • s.position w)
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → Tendsto (fun i=>t i*κ i (p i)) (D.l:Filter ℕ) atTop →
    ∀(v:ℕ→s.carrier){y:E3},Tendsto (fun i=>coordinateToEuclidean (Y i (v i))) (D.l:Filter ℕ) (𝓝 y) →
    (∀x∈S,inner ℝ n x≠inner ℝ n y) →
    ∀R>0,∃ε>0,∀ᶠ i in (D.l:Filter ℕ),∃u∈connectedComponentIn ((fun z=>coordinateToEuclidean (Y i z)) ⁻¹' ball y R) (v i),ε≤t i*κ i u := by
  intro o S b Y κ ow grow v y hit free R rp
  have reg:y∉S:=fun ys=>free y ys rfl
  obtain ⟨Q,cen,baseMig⟩:=at_any_point_outside_the_true_secondary_curvature_set_every_convergent_marked_sequence_yields_a_centered_original_analytic_limit_disk_with_the_same_centers s p v D.l a t D.marks.positive tp reg hit
  have bp(i:ℕ):0<b i:=div_pos (D.marks.positive i) (tp i)
  by_contra fail
  have decay:∀η>0,∀ᶠ i in (D.l:Filter ℕ),∀u∈connectedComponentIn ((fun z=>coordinateToEuclidean (Y i z)) ⁻¹' ball y R) (Q.parameter i 0), surfaceCurvatureScale (fun x=>b i • s.position x) u<η:=by
    intro η ep
    have none:¬∀ᶠ i in (D.l:Filter ℕ),∃u∈connectedComponentIn ((fun z=>coordinateToEuclidean (Y i z)) ⁻¹' ball y R) (v i),η≤t i*κ i u:=fun yes=>fail ⟨η,ep,yes⟩
    filter_upwards [Ultrafilter.eventually_not.mpr none,baseMig] with i no eq u near
    rw [eq] at near
    have small:t i*κ i u<η:=lt_of_not_ge (fun high=>no ⟨u,near,high⟩)
    have sc:=positive_surface_dilation_curvature s.regular_charts s.minimal (bp i) 0 u
    have old:=positive_surface_dilation_curvature s.regular_charts s.minimal (D.marks.positive i) 0 u
    simp only [sub_zero] at sc old
    change t i*surfaceCurvatureScale (fun x=>a i • s.position x) u<η at small
    rw [old] at small
    rw [sc]
    convert small using 1
    dsimp only [b];field_simp
  obtain ⟨m,un,d,dp,dr,parallel⟩:=Q.locally_parallel_tangents_of_curvature_decay_only_on_the_same_centered_material_ball_component bp normal rp (by simpa only [cen] using decay)
  let T:=innerSL ℝ m
  let P:=T.comp coordinateToEuclidean
  let f:=P ∘ Q.position
  have der(z:ℂ)(hz:z∈ball 0 d):HasFDerivAt f (0:ℂ→L[ℝ]ℝ) z:=by
    have ht:=P.hasFDerivAt.comp z ((Q.analytic z (ball_subset_ball dr.le hz)).differentiableAt.hasFDerivAt)
    have e:P.comp (fderiv ℝ Q.position z)=0:=by
      ext v
      change inner ℝ m (coordinateToEuclidean (fderiv ℝ Q.position z v))=0
      exact (real_inner_comm _ _).trans (parallel z hz v)
    exact e ▸ ht
  have same(z:ℂ)(hz:z∈ball 0 d):f z=f 0:=isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball (0:ℂ) d).isPreconnected
    (fun w hw=>(der w hw).differentiableAt.differentiableWithinAt) (fun w hw=>(der w hw).fderiv) hz (mem_ball_self dp)

  have germ:HasCenteredOriginalFlatGerm s p b D.l m (inner ℝ m y) y:=by
    refine ⟨Q,0,mem_ball_self Q.positive,cen,?_⟩
    filter_upwards [ball_mem_nhds (0:ℂ) dp] with z hz
    exact (same z hz).trans (congrArg T cen)
  obtain ⟨x,xs,eq⟩:=every_genuine_planar_germ_of_any_orientation_at_an_intermediate_first_merger_zoom_has_a_true_curvature_singularity_at_its_exact_primary_normal_height D nz wh flat normal p tp tz ow grow un germ
  exact free x xs eq
/-- The positive curvature witnesses and the prescribed ideal label belong to the same actual material points. The curvature threshold is uniform over every subsequent angular precision. -/
theorem FirstMergerRawBlowdown.every_original_ideal_label_at_a_regular_gap_material_point_is_realized_on_its_very_own_ball_component_with_uniformly_positive_secondary_curvature_in_every_neighborhood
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
    ∀{v:ℂ},Tendsto (fun i=>d (j (q i))) (D.l:Filter ℕ) (𝓝 v) → ∀{U:Set E3},U∈𝓝 x → ∃B∈𝓝 x,B⊆U ∧ ∃ε>0,
      ∀V∈𝓝 v,∀ᶠ i in (D.l:Filter ℕ),∃y∈connectedComponentIn ((Z i) ⁻¹' B) (q i),
        ε≤t i*surfaceCurvatureScale (fun u=>a i • s.position u) y ∧ j y∈d.source ∧ d (j y)∈V:=by
  intro c b Z S H here large x gap hit v label U Ux
  have free:x∉S:=fun bad=>gap ⟨x,bad,rfl⟩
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
  obtain ⟨ε,ep,grow⟩:=each_seed_component_of_a_regular_height_gap_point_in_every_secondary_ball_retains_strictly_positive_original_curvature D nz level flat normal p tp tz here large q hit (fun y ys hy=>gap ⟨y,ys,hy⟩) (2*ρ) (by positivity)
  refine ⟨B,Bx,(ball_subset_ball cap).trans RU,ε,ep,?_⟩
  intro V near
  obtain ⟨η,ηp,inside⟩:=Metric.mem_nhds_iff.mp near
  filter_upwards [grow,small ρ ρp (min_le_left _ _) (η/2) (half_pos ηp),Metric.tendsto_nhds.mp hit ρ ρp,Metric.tendsto_nhds.mp label (η/2) (half_pos ηp)] with i out orig close outer
  obtain ⟨y,path,cur⟩:=out
  have close':dist (Y i (q i)) x<ρ:=by rw [eq];exact close
  have reach:y∈connectedComponentIn ((Y i) ⁻¹' B) (q i):=by rw [eq];exact path
  obtain ⟨src,inside'⟩:=orig (q i) close' y reach
  exact ⟨y,path,cur,src,inside (mem_ball.mpr ((dist_triangle (d (j y)) (d (j (q i))) v).trans_lt (by linarith only [inside',outer])))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_seed_component_of_a_regular_height_gap_point_in_every_secondary_ball_retains_strictly_positive_original_curvature
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.every_original_ideal_label_at_a_regular_gap_material_point_is_realized_on_its_very_own_ball_component_with_uniformly_positive_secondary_curvature_in_every_neighborhood
