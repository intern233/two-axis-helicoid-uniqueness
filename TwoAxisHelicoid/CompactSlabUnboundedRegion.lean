import TwoAxisHelicoid.CompactPatchSlabReach
import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Normed.Group.Bounded

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology RealInnerProductSpace

/-- Centers reachable by a compact minimal patch fill a connected
region that avoids its boundary. Such a region must be bounded.
The continuation argument uses the actual inner-ball reach theorem. -/
theorem compact_slab_reachable_region_bounded {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {K : Set M} (compactK : IsCompact K)
    {V : SurfaceEuclideanSpace} {r : ℝ} (positive : 0<r) (unit : ‖V‖=1)
    {E : Set SurfaceEuclideanSpace} (connected : IsPreconnected E)
    (edge : ∀ c∈E, ∀ q∈frontier K, r≤dist (coordinateToEuclidean (Y q)) c)
    (slab : ∀ c∈E, ∀ q∈K, |⟪V,coordinateToEuclidean (Y q)-c⟫|≤r/100)
    {c₀ : SurfaceEuclideanSpace} (cE : c₀∈E) {p : M} (pK : p∈K)
    (near : dist (coordinateToEuclidean (Y p)) c₀<r/4) : Bornology.IsBounded E := by
  let X := coordinateToEuclidean ∘ Y
  let A := {c : SurfaceEuclideanSpace | ∃ q∈K, dist (X q) c<r/4}
  have openA : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    rintro c ⟨q,qK,close⟩
    have ball : ball (X q) (r/4)∈𝓝 c := isOpen_ball.mem_nhds (by
      change dist c (X q)<r/4
      rwa [dist_comm])
    exact Filter.mem_of_superset ball (fun d hd => ⟨q,qK,by
      simpa only [mem_ball,dist_comm] using hd⟩)
  have closedWithin : closure A∩E⊆A := by
    rintro c ⟨closureA,cE⟩
    obtain ⟨d,dA,close⟩ := Metric.mem_closure_iff.mp closureA (r/4) (by positivity)
    obtain ⟨q,qK,qd⟩ := dA
    have nearc : dist (X q) c≤3*r/4 := by
      have triangle := dist_triangle (X q) d c
      rw [dist_comm c d] at close
      linarith
    obtain ⟨s,_,sK,inner⟩ := compact_patch_slab_component_reaches_inner continuousY regular minimal
      compactK positive unit (edge c cE) (slab c cE) qK nearc
    exact ⟨s,interior_subset sK,inner⟩
  have all : E⊆A := connected.subset_of_closure_inter_subset openA ⟨c₀,cE,p,pK,near⟩ closedWithin
  have compactImage := compactK.image (coordinateToEuclidean.continuous.comp continuousY)
  obtain ⟨B,_,bound⟩ := compactImage.isBounded.exists_pos_norm_le
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨B+r/4,?_⟩
  intro c hc
  obtain ⟨q,qK,close⟩ := all hc
  have large : ‖X q‖≤B := bound _ ⟨q,qK,rfl⟩
  have triangle := norm_sub_norm_le c (X q)
  rw [←dist_eq_norm,dist_comm] at triangle
  linarith

/-- A compact minimal patch in a thin slab cannot approach an
unbounded connected region of centers whose balls avoid its boundary. -/
theorem compact_slab_avoids_unbounded_region {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {K : Set M} (compactK : IsCompact K)
    {V : SurfaceEuclideanSpace} {r : ℝ} (positive : 0<r) (unit : ‖V‖=1)
    {E : Set SurfaceEuclideanSpace} (connected : IsPreconnected E) (unbounded : ¬Bornology.IsBounded E)
    (edge : ∀ c∈E, ∀ q∈frontier K, r≤dist (coordinateToEuclidean (Y q)) c)
    (slab : ∀ c∈E, ∀ q∈K, |⟪V,coordinateToEuclidean (Y q)-c⟫|≤r/100) :
    ∀ c∈E, ∀ p∈K, r/4≤dist (coordinateToEuclidean (Y p)) c := by
  intro c cE p pK
  by_contra! close
  exact unbounded (compact_slab_reachable_region_bounded continuousY regular minimal compactK
    positive unit connected edge slab cE pK close)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.compact_slab_avoids_unbounded_region
