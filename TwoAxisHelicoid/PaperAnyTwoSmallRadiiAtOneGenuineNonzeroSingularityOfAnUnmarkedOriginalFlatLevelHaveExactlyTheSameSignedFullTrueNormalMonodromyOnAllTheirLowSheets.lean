import TwoAxisHelicoid.PaperTheActualSignedFiberAdvanceOfAThinPositivelyParametrizedOneTurnIsExactlyTheUnconditionalWholeSheetMonodromyDataAtItsRadius
import TwoAxisHelicoid.PaperOnceTheTwoTrueMaterialEdgesOfAnAnnularStripAreOrderedTheSignedNormalFiberShiftAndWholeReturnRankRecognizedAtBothEndpointsAreIdentical
import TwoAxisHelicoid.PaperOneBasedLowSeedMonodromyDatumOfAnActualOriginalBlowdownIsObtainedFromItsUniformLowSeedReturnsAcrossAllStartingRaysAndArbitrarilyThinSlabs
import TwoAxisHelicoid.PaperAtEachNonzeroSingularityOfASpecifiedUnmarkedFlatBlowdownEveryActualCompactAnnularRectangleHasAnEmbeddedOriginalSpiralWithUniformCurvatureAndNormalControlThroughItsEntireInterturnBand
import TwoAxisHelicoid.PaperEveryOriginalSheetInOneFullThinBandAlongARegularPlanePathProjectsTransversely
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace unitInterval
theorem any_two_based_low_seed_monodromy_data_on_circles_about_one_genuine_nonzero_flat_level_singularity_inside_its_regular_punctured_annulus_have_equal_orientation_and_equal_entire_rank
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(shr:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (sing:∀z∈S,∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      K<surfaceCurvatureScale (fun w=>a i • s.position w) p)
    (regular:∀z∉S,∃V∈𝓝 z,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun w=>a i • s.position w) p≤B)
    (hits:∀z∈L,∀V∈𝓝 z,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (miss:∀z∉L,∃V∈𝓝 z,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {z m:E3}{c:ℝ}(nz:z≠0)(zs:z∈S)(level:inner ℝ z m=c)(flat:IsFlatBlowdownPlane A m c)
    {lo hi:ℝ}(lp:0<lo)(lh:lo≤hi)(small:hi<‖z‖){e₀ e₁:ℝ}{j₀ j₁:ℕ}(sg₀:e₀=1 ∨ e₀= -1)(sg₁:e₁=1 ∨ e₁= -1)
    (L₀:HasBasedMaterialMonodromyAtRealRay s N a l z flat.1 lo e₀ j₀)
    (L₁:HasBasedMaterialMonodromyAtRealRay s N a l z flat.1 hi e₁ j₁):e₀=e₁ ∧ j₀=j₁:=by
  let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
  let P:=concentrationPlaneProjection flat.1
  let J:=concentrationPlaneInclusion flat.1
  let ray:=fun x:ℝ=>orientationRay (x:OrientationCircle)
  let ρ:C(unitInterval,ℝ):=⟨fun t=>lo+(hi-lo)*t.val,by fun_prop⟩
  have low:ρ 0=lo:=by simp [ρ]
  have high:ρ 1=hi:=by simp [ρ]
  have rr(t:unitInterval):ρ t∈Icc lo hi:=by
    have dn:=sub_nonneg.mpr lh
    have w:=mul_le_mul_of_nonneg_left t.property.2 dn
    change lo≤lo+(hi-lo)*t.val ∧ lo+(hi-lo)*t.val≤hi
    constructor <;> linarith only [w,mul_nonneg dn t.property.1]
  let Y:=fun (r θ:ℝ)=>z+J (r • ray θ)
  have plane(r θ:ℝ):inner ℝ (Y r θ) m=c:=by
    have zero:inner ℝ (J (r • ray θ)) m=0:=(normalReferencePlane_mem m _).mp ((normalReferencePlaneCoordinates flat.1) _).property
    exact (inner_add_left _ _ _).trans (by rw [zero,add_zero,level])
  let B:C(unitInterval,E3):=⟨fun t=>Y (ρ t) 0,continuous_const.add (J.continuous.comp (ρ.continuous.smul continuous_const))⟩
  have domain(t:unitInterval):B t∉S:=by
    intro sy
    have pos:=lp.trans_le (rr t).1
    have sep:dist (B t) z=ρ t:=by
      rw [dist_eq_norm,show B t-z=J (ρ t • ray 0) by change z+_-z=_;abel,(concentrationPlaneProjection_properties flat.1).2.2.2,norm_smul,Real.norm_of_nonneg pos.le,show ‖ray 0‖=1 from orientationRay_norm _,mul_one]
    have ne:z≠B t:=(dist_pos.mp (sep.trans_gt pos)).symm
    have seg:=distinct_singularities_in_one_genuine_flat_level_of_any_original_surface_have_the_origin_on_the_segment_between_them s finer shr A sing regular hits miss flat zs sy level (plane _ _) ne
    have incl:segment ℝ z (B t)⊆closedBall z (ρ t):=(convex_closedBall z _).segment_subset (mem_closedBall_self pos.le) (mem_closedBall.mpr sep.le)
    have bnd:=mem_closedBall.mp (incl seg)
    rw [dist_zero_left] at bnd
    exact ((rr t).2.trans_lt small).not_ge bnd
  obtain ⟨δ,dp,tr⟩:=the_original_normal_is_transverse_throughout_a_uniform_band_over_any_compact_regular_flat_set s normal finer A regular hits miss flat (isCompact_range B.continuous) (by rintro x ⟨t,rfl⟩;exact ⟨plane _ _,domain t⟩)
  obtain ⟨h₀,hp₀,t₀⟩:=L₀
  obtain ⟨h₁,hp₁,t₁⟩:=L₁
  let ε:=min δ (min h₀ h₁)
  have ep:0<ε:=lt_min dp (lt_min hp₀ hp₁)
  obtain ⟨τ,_,material⟩:=every_nonzero_singularity_in_one_true_flat_level_supports_an_embedded_original_polar_spiral_with_small_curvature_and_nearly_polar_normals_on_its_entire_material_band s normal finer shr A sing regular hits miss zs nz (level ▸ flat) lp lh small 1 ep
  obtain ⟨i,caps,⟨G,em,body,_,_⟩,owner₀,owner₁⟩:=(tr.and (material.and (t₀.and t₁))).exists
  let D:=Icc lo hi ×ˢ Icc (0:ℝ) 1
  let mapD:C(unitInterval×unitInterval,D):=⟨fun t=>⟨(ρ t.1,t.2.val),rr t.1,t.2.property⟩,by fun_prop⟩
  let F:C(unitInterval×unitInterval,s.carrier):=⟨fun t=>G (mapD t).val,em.continuous.comp mapD.continuous⟩
  let g:=fun (t:unitInterval)=>(⟨fun u=>F (t,u),F.continuous.comp (continuous_const.prodMk continuous_id)⟩:C(unitInterval,s.carrier))
  let p:C(unitInterval,s.carrier):=⟨fun t=>F (t,0),F.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let q:C(unitInterval,s.carrier):=⟨fun t=>F (t,1),F.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let H:=fun v:s.carrier=>inner ℝ (X i v) m
  let ν:=fun v:s.carrier=>inner ℝ m (N (coordinateToEuclidean (s.position v)))
  let v:=fun t u:unitInterval=>inner ℝ (X i (g t u)-z) m
  have raw(t u:unitInterval):|v t u|<ε ∧ ν (g t u)≠0 ∧ X i (g t u)=Y (ρ t) u.val+v t u • m:=by
    have h:=body (mapD (t,u)).val (mapD (t,u)).property
    exact ⟨h.1.trans_le (min_le_right _ _),h.2⟩
  have proj(t u:unitInterval):P (X i (g t u))=P z+ρ t • ray u.val:=by
    rw [(raw t u).2.2]
    change P (z+J (ρ t • ray u.val)+v t u • m)=_
    rw [P.map_add,P.map_smul,(concentrationPlaneProjection_properties flat.1).2.1,smul_zero,add_zero,P.map_add,(concentrationPlaneProjection_properties flat.1).1]
  have heights(t u:unitInterval):H (g t u)-c=v t u:=by
    change inner ℝ (X i (g t u)) m-c=_
    rw [(raw t u).2.2,inner_add_left,plane,real_inner_smul_left,real_inner_self_eq_norm_sq,flat.1]
    ring
  have torus:ray 1=ray 0:=by change orientationRay ((1:ℝ):OrientationCircle)=orientationRay ((0:ℝ):OrientationCircle);rw [AddCircle.coe_period];rfl
  have bp(t:unitInterval):P (B t)=P z+ρ t • ray 0:=by change P (z+J (ρ t • ray 0))=_;rw [P.map_add,(concentrationPlaneProjection_properties flat.1).1]
  have left(t:unitInterval):P (X i (p t))=P (B t) ∧ |H (p t)-c|<δ:=by
    refine ⟨(proj t 0).trans (bp t).symm,?_⟩
    change |H (g t 0)-c|<δ
    rw [heights];exact (raw t 0).1.trans_le (min_le_left _ _)
  have right(t:unitInterval):P (X i (q t))=P (B t) ∧ |H (q t)-c|<δ:=by
    refine ⟨?_,?_⟩
    · change P (X i (g t 1))=_
      rw [proj,bp]
      exact congrArg (fun x:ℂ=>P z+ρ t • x) torus
    · change |H (g t 1)-c|<δ
      rw [heights];exact (raw t 1).1.trans_le (min_le_left _ _)
  let π:=fun x:E3=>x-inner ℝ x m • m
  let E:=fun p q:s.carrier=>{h:ℝ|h∈Ioo (H p) (H q) ∧ π (X i p)+h • m∈range (X i)}
  let datum:=fun (t:unitInterval)(e:ℝ)(j:ℕ)=>
    (e=1 ∧ H (p t)<H (q t) ∧ Nat.card (E (p t) (q t))=j) ∨
    (e= -1 ∧ H (q t)<H (p t) ∧ Nat.card (E (q t) (p t))=j)
  have identify(t:unitInterval)(e:ℝ)(j:ℕ)(sg:e=1 ∨ e= -1)(h:ℝ)(eh:ε≤h)
      (current:∀w:s.carrier,∀b:ℝ,|b|<h → X i w=Y (ρ t) 0+b • m →
        ∃b':C(unitInterval,s.carrier),b' 0=w ∧ (∀u:unitInterval,P (X i (b' u))=P z+ρ t • ray (e*u.val) ∧ ν (b' u)≠0) ∧
        H w<H (b' 1) ∧ Nat.card (E w (b' 1))=j):datum t e j:=by
    apply one_transverse_counterclockwise_material_turn_identifies_both_the_signed_orientation_and_the_entire_return_rank_of_the_true_low_seed_monodromy_at_its_radius s normal (A.positive i) flat.1 (P z) (ρ t) e sg j (g t) (fun u=>⟨proj t u,(raw t u).2.1⟩)
    intro w member
    rcases member with rfl|rfl
    · exact current _ _ ((raw t 0).1.trans_le eh) (raw t 0).2.2
    · apply current _ _ ((raw t 1).1.trans_le eh)
      have goal:= (raw t 1).2.2
      change X i (g t 1)=z+J (ρ t • ray 1)+v t 1 • m at goal
      rwa [torus] at goal
  have a₀:datum 0 e₀ j₀:=identify 0 e₀ j₀ sg₀ h₀ ((min_le_right _ _).trans (min_le_left _ _)) (by rw [low];exact owner₀)
  have a₁:datum 1 e₁ j₁:=identify 1 e₁ j₁ sg₁ h₁ ((min_le_right _ _).trans (min_le_right _ _)) (by rw [high];exact owner₁)
  exact the_signed_monodromy_data_of_two_transverse_original_circle_edges_joined_by_a_thin_radial_strip_have_identical_sign_and_identical_complete_rank s normal (A.positive i) flat.1 B p q c δ e₀ e₁ j₀ j₁ (fun _=>plane _ _) left right
    (fun t=>caps _ ⟨t,rfl⟩) a₀ a₁
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_two_based_low_seed_monodromy_data_on_circles_about_one_genuine_nonzero_flat_level_singularity_inside_its_regular_punctured_annulus_have_equal_orientation_and_equal_entire_rank
