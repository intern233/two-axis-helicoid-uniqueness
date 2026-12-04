import TwoAxisHelicoid.PaperActualLocalFilledConormal
import TwoAxisHelicoid.PaperFilledConormalChartPatching

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped ContDiff Topology

theorem BlowdownRegularAtlas.filled_leaf_primitive_of_regular_exact_conormal
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ y ∉ S, ∃ V ∈ 𝓝 y, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    {x : E3} (xr : x ∈ L \ S) (R : PhysicalLeafConormalData (A.leaf x \ {0})) :
    letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
    ∃ G : RemovableLeafPoint (A.leaf x) S → E3 × RawSpatialCoordinates, Continuous G ∧
      (∀ p, Tendsto (fun q : RemovableLeafPoint (A.leaf x) S =>
        (R.normal q.position,R.primitive q.position)) (𝓝[≠] p) (𝓝 (G p))) ∧
      (∀ p, ‖(G p).1‖ = 1) ∧
      ∀ (P : RemovableLeafChart (A.leaf x) S) c, c ∈ P.domain →
        HasFDerivAt (fun z => (G (P.point z)).2)
          ((-(rawCrossContinuous (surfaceCartesianEquiv ((G (P.point c)).1)))).comp (fderiv ℝ P.X c)) c := by
  let W := RemovableLeafPoint (A.leaf x) S
  let C := A.removableLeafChartCore finer regular xr
  let _ := C.toTopologicalSpace
  let _ := C.toChartedSpace
  let _ := A.removableLeaf_hausdorff finer regular xr
  let H := fun q : W => (R.normal q.position,R.primitive q.position)
  have build (P : RemovableLeafChart (A.leaf x) S) (c : ℂ) (cd : c ∈ P.domain) :
      ∃ J : DeletedDiskLocalFilling H (P.point c), J.center = c ∧ (J.chart.symm : ℂ → W) = P.point ∧
        ∀ z ∈ ball c J.radius, ‖(J.value z).1‖ = 1 ∧
          HasFDerivAt (fun w => (J.value w).2)
            ((-(rawCrossContinuous (surfaceCartesianEquiv (J.value z).1))).comp (fderiv ℝ P.X z)) z := by
    obtain ⟨r,rp,within,v,f,vc,df,original⟩ := P.physical_conormal_local_filling R cd
    let e := C.openPartialHomeomorph P.toPartialEquiv (show P.toPartialEquiv ∈ C.atlas from ⟨P,rfl⟩)
    let J : DeletedDiskLocalFilling H (P.point c) := {
      chart := e, center := c, radius := r, positive := rp, inTarget := within,
      centered := rfl, value := fun w => (v w,f w)
      continuous_value := vc.prodMk (fun w hw => (df w hw).2.continuousAt.continuousWithinAt)
      original := by
        intro z zb nz
        change (R.normal (P.point z).position,R.primitive (P.point z).position) = _
        rw [P.point_position (within zb)]
        exact Prod.ext (original z ⟨zb,nz⟩).1 (original z ⟨zb,nz⟩).2 }
    exact ⟨J,rfl,rfl,df⟩
  have centerFor (p : W) : ∃ P : RemovableLeafChart (A.leaf x) S, P.point P.center = p := by
    obtain ⟨P,center⟩ := A.removableLeaf_has_chart xr p
    exact ⟨P,RemovableLeafPoint.ext ((P.point_position P.center_mem).trans center)⟩
  have all (p : W) : Nonempty (DeletedDiskLocalFilling H p) := by
    obtain ⟨P,center⟩ := centerFor p
    obtain ⟨J,_⟩ := build P P.center P.center_mem
    exact center ▸ ⟨J⟩
  obtain ⟨G,ct,lim,fit⟩ := patch_all_deleted_disk_fillings H all
  have data (P : RemovableLeafChart (A.leaf x) S) (c : ℂ) (cd : c ∈ P.domain) :
      ‖(G (P.point c)).1‖ = 1 ∧ HasFDerivAt (fun z => (G (P.point z)).2)
        ((-(rawCrossContinuous (surfaceCartesianEquiv (G (P.point c)).1))).comp (fderiv ℝ P.X c)) c := by
    obtain ⟨J,cj,inv,law⟩ := build P c cd
    have eq (z : ℂ) (inside : z ∈ ball c J.radius) : G (P.point z) = J.value z := by
      exact (congrArg G (congrFun inv z).symm).trans (fit _ J _ (cj.symm ▸ inside))
    have cb : c ∈ ball c J.radius := mem_ball_self J.positive
    have germ : (fun z => (G (P.point z)).2) =ᶠ[𝓝 c] fun z => (J.value z).2 :=
      Filter.eventually_of_mem (ball_mem_nhds c J.positive) (fun z hz => congrArg Prod.snd (eq z hz))
    rw [eq c cb]
    exact ⟨(law c cb).1,(law c cb).2.congr_of_eventuallyEq germ⟩
  refine ⟨G,ct,lim,?_,fun P c cd => (data P c cd).2⟩
  intro p
  obtain ⟨P,center⟩ := centerFor p
  exact center ▸ (data P P.center P.center_mem).1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.filled_leaf_primitive_of_regular_exact_conormal

