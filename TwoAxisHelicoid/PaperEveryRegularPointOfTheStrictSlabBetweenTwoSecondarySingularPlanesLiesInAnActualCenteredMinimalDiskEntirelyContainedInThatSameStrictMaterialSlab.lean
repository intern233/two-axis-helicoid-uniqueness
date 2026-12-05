import TwoAxisHelicoid.PaperEveryCenteredMaterialDiskThroughTwoOrderedSecondarySingularLevelsStaysStrictlyBetweenThemAndPerScaleCurvatureControlGivesUniformProportionalPhysicalChordRadii
import TwoAxisHelicoid.PaperInEachExactAffineSliceOfTheSecondarySpatialSupportTheComponentContainingAnyMarkCanReachEveryRadiusWithoutPassingAnyNonincidentSingularHeight
import TwoAxisHelicoid.PaperEveryClosedSpatialSetLocallyFilledByGenuineMinimalDisksAttainsItsBoundedBelowAffineHeightAndAnIsolatedSupportingBoundaryContactIsImpossible
import TwoAxisHelicoid.PaperEveryMaterialSequenceWhoseTranslatedSecondaryPositionsConvergeToARegularPointHasATrueCenteredLimitDiskThroughTheSameMarkedSequence
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff Manifold unitInterval

/-- All regular interior points have actual same-filter harmonic conformal
disks contained in the strict material slab up to their parameter boundary. -/
theorem every_regular_point_of_the_strict_material_slab_between_two_secondary_singular_levels_has_a_centered_genuine_harmonic_disk_contained_in_that_open_slab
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
    let L:=materialSetTrace D.l (fun i=>range (Z i))
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀lo∈S,∀hi∈S,
      let K:={x:E3|x∈L ∧ H x∈Ioo (H lo) (H hi)}
      ∀x∈K,x∉S → ∃Q:CenteredOriginalLimitDisk s p b D.l,coordinateToEuclidean (Q.position 0)=x ∧
        ∀v∈ball (0:ℂ) Q.radius,coordinateToEuclidean (Q.position v)∈K := by
  intro o b Y Z S H L here lo low hi high K x xK reg
  have bp(i:ℕ):0<b i:=div_pos (D.marks.positive i) (tp i)
  have cl(i:ℕ):IsClosed (range (Z i)):=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (p i) (bp i)) |>.isClosed_range
  obtain ⟨q,hit⟩:=a_material_trace_of_nonempty_closed_images_selects_a_marked_sequence_at_every_one_of_its_points D.l Z p cl xK.1
  obtain ⟨Q,atx,_⟩:=at_any_point_outside_the_true_secondary_curvature_set_every_convergent_marked_sequence_yields_a_centered_original_analytic_limit_disk_with_the_same_centers
    s p q D.l a t D.marks.positive tp reg hit
  have bands:=every_centered_material_disk_whose_center_is_strictly_between_two_true_secondary_singular_levels_stays_strictly_between_them_on_its_entire_domain
    D nz wh flat normal p tp tz here lo low hi high Q (by change H (coordinateToEuclidean (Q.position 0))∈_;rw [atx];exact xK.2)
  refine ⟨Q,atx,?_⟩
  intro v hv
  have cv:Tendsto (fun i=>Z i (Q.parameter i v)) (D.l:Filter ℕ) (𝓝 (coordinateToEuclidean (Q.position v))):=
    coordinateToEuclidean.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at hv)
  refine ⟨?_,bands v hv⟩
  intro V Vn
  exact (cv.eventually Vn).mono (fun i mem=>⟨Z i (Q.parameter i v),mem_range_self _,mem⟩)

/-- The physical plaque interface is produced from the true C¹ jets. -/
theorem a_set_filled_by_genuine_centered_original_limit_disks_has_local_physical_minimal_plaques
    {s:PaperSurface}{p:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{K:Set E3}
    (all:∀x∈K,∃Q:CenteredOriginalLimitDisk s p b l,coordinateToEuclidean (Q.position 0)=x ∧
      ∀v∈ball (0:ℂ) Q.radius,coordinateToEuclidean (Q.position v)∈K):
    HasLocalPhysicalMinimalPlaques K := by
  intro x hx
  obtain ⟨Q,atx,inK⟩:=all x hx
  let X:=coordinateToEuclidean ∘ Q.position
  have at0:(0:ℂ)∈ball 0 Q.radius:=mem_ball_self Q.positive
  have harm:=Q.harmonic 0 at0
  have der: fderiv ℝ X 0=coordinateToEuclidean.comp (fderiv ℝ Q.position 0):=
    (coordinateToEuclidean.hasFDerivAt.comp 0 (harm.1.differentiableAt (by simp)).hasFDerivAt).fderiv
  obtain ⟨eq,ortho⟩:=(conformalCoordinateDerivatives_iff_dot (harm.1.differentiableAt (by simp))).mp (Q.conformal 0 at0)
  refine ⟨X,0,atx,Filter.mem_of_superset (ball_mem_nhds (0:ℂ) Q.positive) inK,harm.comp_CLM coordinateToEuclidean,?_⟩
  rw [der]
  let A:=coordinateToEuclidean.comp (fderiv ℝ Q.position 0)
  have same:‖A 1‖^2=‖A Complex.I‖^2:=by
    rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,inner_eq_dot,inner_eq_dot]
    exact eq
  have per:inner ℝ (A 1) (A Complex.I)=0:=by rw [inner_eq_dot];exact ortho
  exact ⟨⟨per,by nlinarith only [same,norm_nonneg (A 1),norm_nonneg (A Complex.I)]⟩,surfaceCartesianEquiv.symm.injective.comp (Q.regular 0 at0)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_regular_point_of_the_strict_material_slab_between_two_secondary_singular_levels_has_a_centered_genuine_harmonic_disk_contained_in_that_open_slab
#print axioms TwoAxisHelicoid.Paper.a_set_filled_by_genuine_centered_original_limit_disks_has_local_physical_minimal_plaques
