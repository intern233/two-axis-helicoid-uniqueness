import TwoAxisHelicoid.PaperEveryGenuinePlanarGermOnAnIntermediateFirstMergerZoomLiesAtTheExactHeightOfATrueCurvatureSingularityWithoutAnyPriorRestrictionOnTheNormalOfTheGerm
import TwoAxisHelicoid.PaperVanishingCurvatureInOnePointedMaterialWindowForcesAConstantTangentPlaneOnAnActualOpenMinimalDisk
import TwoAxisHelicoid.PaperEveryMaterialSequenceWhoseTranslatedSecondaryPositionsConvergeToARegularPointHasATrueCenteredLimitDiskThroughTheSameMarkedSequence
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

theorem at_any_material_point_of_a_nonsingular_height_every_spatial_neighborhood_of_a_concentrating_secondary_core_zoom_retains_strictly_positive_original_curvature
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
    ∀R>0,∃ε>0,∀ᶠ i in (D.l:Filter ℕ),∃u:s.carrier,dist (coordinateToEuclidean (Y i u)) y<R ∧ ε≤t i*κ i u := by
  intro o S b Y κ ow grow v y hit free R rp
  have reg:y∉S:=fun ys=>free y ys rfl
  obtain ⟨Q,cen,_⟩:=at_any_point_outside_the_true_secondary_curvature_set_every_convergent_marked_sequence_yields_a_centered_original_analytic_limit_disk_with_the_same_centers s p v D.l a t D.marks.positive tp reg hit
  have bp(i:ℕ):0<b i:=div_pos (D.marks.positive i) (tp i)
  by_contra fail
  have decay:∀η>0,∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,dist (coordinateToEuclidean (Y i u)) y<R → surfaceCurvatureScale (fun x=>b i • s.position x) u<η:=by
    intro η ep
    have none:¬∀ᶠ i in (D.l:Filter ℕ),∃u:s.carrier,dist (coordinateToEuclidean (Y i u)) y<R ∧ η≤t i*κ i u:=fun yes=>fail ⟨η,ep,yes⟩
    filter_upwards [Ultrafilter.eventually_not.mpr none] with i no u near
    have small:t i*κ i u<η:=lt_of_not_ge (fun high=>no ⟨u,near,high⟩)
    have sc:=positive_surface_dilation_curvature s.regular_charts s.minimal (bp i) 0 u
    have old:=positive_surface_dilation_curvature s.regular_charts s.minimal (D.marks.positive i) 0 u
    simp only [sub_zero] at sc old
    change t i*surfaceCurvatureScale (fun x=>a i • s.position x) u<η at small
    rw [old] at small
    rw [sc]
    convert small using 1
    dsimp only [b];field_simp
  obtain ⟨m,un,d,dp,dr,parallel⟩:=Q.locally_parallel_tangents_of_centered_curvature_decay bp normal rp (by simpa only [cen] using decay)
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
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_any_material_point_of_a_nonsingular_height_every_spatial_neighborhood_of_a_concentrating_secondary_core_zoom_retains_strictly_positive_original_curvature
