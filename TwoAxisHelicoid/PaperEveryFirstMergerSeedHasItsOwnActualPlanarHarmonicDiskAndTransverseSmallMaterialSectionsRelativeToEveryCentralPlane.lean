import TwoAxisHelicoid.PaperEveryGenuineHarmonicLimitDiskThroughTheOnlyPossibleSingularityOfACentralFlatBlowdownLiesInTheCentralPlane
import TwoAxisHelicoid.PaperFirstMergerBlowdownCarriesTrueNormalizedMarks
import TwoAxisHelicoid.PaperTheSameInitiallyDetachedFirstMergerSeedProducesAnImmersedHarmonicLimitDiskThroughTheNormalizedOriginAlongTheOriginalBlowdownUltrafilter
import TwoAxisHelicoid.PaperAPlanarImmersedLimitOfTrueMaterialDisksHasAFixedProjectedCentralSubdiskWithContinuousTransverseOriginalSectionsAndUniformlyVanishingHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- The finite singular locus on a genuine central plane allows every original
first-merger seed to begin a transverse section at the origin on that same plane. -/
theorem every_actual_first_merger_has_a_uniform_transverse_central_material_disk_through_its_designated_seed_for_each_central_plane
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0):
    let X:=coordinateToEuclidean ∘ s.position
    let Y:=fun i (q:s.carrier)=>a i • X q
    let P:=concentrationPlaneProjection flat.1
    ∃r:ℝ,0<r ∧ r<1 ∧ ∃φ:ℕ→ℂ→s.carrier,
      (∀ᶠ i in (D.l:Filter ℕ),ContinuousOn (φ i) (closedBall 0 r) ∧ D.marks.point i∈φ i '' ball 0 r ∧
        ∀z∈closedBall (0:ℂ) r,P (Y i (φ i z))=z ∧ inner ℝ m (N (X (φ i z)))≠0) ∧
      ∀ε:ℝ,0<ε→∀ᶠ i in (D.l:Filter ℕ),∀z∈closedBall (0:ℂ) r,|inner ℝ m (Y i (φ i z))|<ε:=by
  obtain ⟨u,v,sing⟩:=every_flat_central_plane_in_an_arbitrary_original_blowdown_has_at_most_two_nonzero_genuine_singularities s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat
  obtain ⟨ψ,H,center,zero,an,ha,points,diff,lim,dlim⟩:=the_same_initially_detached_first_merger_seed_has_a_centered_harmonic_immersed_limit_disk_through_the_origin_along_the_prescribed_blowdown_filter
    D.marks D.l D.finer D.outside
  let Q:ActualRegularLimitPatch s a D.l D.L 0:=
    ⟨ψ,H,zero,an,ha,fun z hz=>(points z hz).1,fun z hz=>(points z hz).2.1,fun z hz=>(points z hz).2.2,diff,lim,dlim⟩
  have planar:=every_actual_harmonic_limit_disk_centered_at_zero_in_an_unmarked_raw_blowdown_lies_in_each_genuine_central_plane D.atlas flat (Q:=Q) (by
    apply ((finite_singleton v).insert u).subset
    rintro x ⟨⟨xs,level⟩,ne⟩
    rcases sing x xs level with z|e|e
    · exact (ne z).elim
    · exact Or.inl e
    · exact Or.inr e)
  have radius:0<(1/4096:ℝ):=by norm_num
  exact a_planar_immersed_limit_of_genuine_material_disks_yields_a_fixed_transverse_closed_central_section_with_uniformly_vanishing_height
    normal flat.1 D.atlas.positive radius an zero (points 0 (mem_ball_self radius)).2.1 planar (D.finer center) diff lim dlim
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_actual_first_merger_has_a_uniform_transverse_central_material_disk_through_its_designated_seed_for_each_central_plane
