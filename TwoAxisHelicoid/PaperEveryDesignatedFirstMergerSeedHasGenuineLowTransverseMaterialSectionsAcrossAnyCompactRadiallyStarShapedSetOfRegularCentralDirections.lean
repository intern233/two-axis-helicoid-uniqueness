import TwoAxisHelicoid.PaperOneSmallLowTransverseOriginalSectionExtendsThroughEveryCompactRadiallyStarShapedRegularCentralRegionWithUniformPhysicalHeightControl
import TwoAxisHelicoid.PaperEveryFirstMergerSeedHasItsOwnActualPlanarHarmonicDiskAndTransverseSmallMaterialSectionsRelativeToEveryCentralPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- The same original seed supports sections of arbitrarily small total height on
each compact radial region avoiding all off-origin central singularities. -/
theorem the_designated_seed_of_every_first_merger_has_uniformly_low_transverse_sections_across_each_compact_radially_star_shaped_regular_central_domain
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0):
    let X:=coordinateToEuclidean ∘ s.position
    let Z:=fun i (p:s.carrier)=>a i • X p
    let P:=concentrationPlaneProjection flat.1
    let J:=concentrationPlaneInclusion flat.1
    ∃r>0,r<1 ∧ ∀H:Set ℂ,IsCompact H→(∀z∈H,∀u∈Icc (0:ℝ) 1,u • z∈H)→
      (∀z∈H,z≠0→J z∉D.P)→∀ε>0,∀ᶠ i in (D.l:Filter ℕ),∃F:ℂ→s.carrier,
      ContinuousOn F ({z|‖z‖≤r} ∪ H) ∧ D.marks.point i∈F '' ball 0 r ∧
      ∀z∈({z|‖z‖≤r} ∪ H),P (Z i (F z))=z ∧ inner ℝ m (N (X (F z)))≠0 ∧ |inner ℝ (Z i (F z)) m|<ε := by
  intro X Z P J
  obtain ⟨r,rp,ro,f,data,low⟩:=every_actual_first_merger_has_a_uniform_transverse_central_material_disk_through_its_designated_seed_for_each_central_plane D normal flat
  refine ⟨r,rp,ro,?_⟩
  intro H compact radial clear ε ep
  obtain ⟨d,dp,extend⟩:=a_low_transverse_material_disk_extends_to_every_compact_radially_star_shaped_regular_central_region_with_arbitrarily_small_height s normal D.finer D.atlas D.regular D.hits D.outside flat rp ep compact radial clear
  have proj(v:E3):J (P v)=v-inner ℝ v m • m:=by
    change (((normalReferencePlaneCoordinates flat.1) ((normalReferencePlaneCoordinates flat.1).symm
      ((normalReferencePlane m).orthogonalProjectionOnto v)):normalReferencePlane m):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection flat.1,fixedNormalProjection_apply]
    rfl
  filter_upwards [extend,data,low d dp,low ε ep] with i ext inside small tiny
  obtain ⟨cf,⟨z,hz,seed⟩,graph⟩:=inside
  obtain ⟨F,cF,keep,gF⟩:=ext (f i) (cf.mono (fun _ h=>mem_closedBall_zero_iff.mpr h)) (by
    intro w hw
    have closed:w∈closedBall 0 r:=mem_closedBall_zero_iff.mpr hw
    exact ⟨(graph _ closed).1,(graph _ closed).2,(by rw [real_inner_comm];exact tiny w closed)⟩) (by
    intro w eq
    have room:w∈closedBall 0 r:=mem_closedBall_zero_iff.mpr eq.le
    let v:=Z i (f i w)
    refine ⟨inner ℝ m v,small w room,?_⟩
    have p:P v=w:=(graph w room).1
    change v=J w+inner ℝ m v • m
    rw [←p,proj,real_inner_comm m v,sub_add_cancel])
  exact ⟨F,cF,⟨z,hz,(keep z (mem_ball_zero_iff.mp hz).le).trans seed⟩,gF⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_designated_seed_of_every_first_merger_has_uniformly_low_transverse_sections_across_each_compact_radially_star_shaped_regular_central_domain
