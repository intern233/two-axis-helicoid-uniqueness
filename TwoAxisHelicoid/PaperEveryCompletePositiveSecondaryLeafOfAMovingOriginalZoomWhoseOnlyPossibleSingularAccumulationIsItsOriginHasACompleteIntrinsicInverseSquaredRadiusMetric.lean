import TwoAxisHelicoid.PaperEveryIntrinsicSecondaryLeafOfAMovingOriginalZoomHasTheGenuineInducedAndRadiallyRescaledMetricsAndInteriorDiskBarriers
import TwoAxisHelicoid.PaperAllRegularLeavesNearEachRegularPointOfAGenuinelyTranslatedSecondaryMaterialZoomHaveUniformGenuineEmbeddedIntrinsicDiskBarriers
import TwoAxisHelicoid.PaperRegularPlaqueRadialCompleteness
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold
open DifferentialGeometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- A leaf whose only possible singular accumulation is the origin has a complete radially rescaled metric, even when other leaves reach other singular points. -/
theorem SecondaryBlowdownAtlas.single_accumulation_intrinsicLeaf_radial_complete
    {s:PaperSurface} {centers:ℕ→s.carrier} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S:Set E3} (A:SecondaryBlowdownAtlas s centers a l S (secondaryMaterialTrace s centers a l)) {x:E3} (regular:x∈secondaryMaterialTrace s centers a l\S)
    (atOrigin:(0:E3)∈S) (isolated:closure (A.leaf x) ∩ S⊆{0})
    (bounded:∀z∉S,∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,
      dist (coordinateToEuclidean (centeredCurvatureDilation s.position (centers i) (a i) p)) z<R →
      surfaceCurvatureScale (centeredCurvatureDilation s.position (centers i) (a i)) p≤B) :
    letI := A.intrinsicLeafTopology regular
    letI := A.intrinsicLeafChartedSpace regular
    letI := A.intrinsicLeaf_isManifold regular
    letI := A.intrinsicLeaf_hausdorff regular
    letI := (A.intrinsicLeaf_countability regular).1
    ∃ g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicSecondaryLeaf A x),
      (∀ q v w,g.inner q v w=(‖q.position‖^2)⁻¹*(A.intrinsicLeafInducedMetric regular).inner q v w) ∧
      DifferentialGeometry.RiemannianMetricComplete g := by
  let _ := A.intrinsicLeafTopology regular
  let _ := A.intrinsicLeafChartedSpace regular
  let _ := A.intrinsicLeaf_isManifold regular
  let _ := A.intrinsicLeaf_hausdorff regular
  let _ := (A.intrinsicLeaf_countability regular).1
  let _ := A.intrinsicLeaf_pathConnected regular
  let X:=IntrinsicSecondaryLeaf.position (A:=A) (x:=x)
  have inside (q:IntrinsicSecondaryLeaf A x) : X q∈secondaryMaterialTrace s centers a l\S := A.leaf_subset_regular regular q.mem_leaf
  have away (q:IntrinsicSecondaryLeaf A x) : X q ≠ 0 := fun eq => (inside q).2 (eq ▸ atOrigin)
  obtain ⟨g,form⟩ := A.intrinsicLeaf_radial_metric regular atOrigin
  have speed (q:IntrinsicSecondaryLeaf A x) (v:TangentSpace 𝓘(ℝ,ℂ) q) :
      Real.sqrt (g.inner q v v)=‖mvfderiv 𝓘(ℝ,ℂ) X q v‖/‖X q‖ := by
    have induced : (A.intrinsicLeafInducedMetric regular).inner q v v =
        ‖mvfderiv 𝓘(ℝ,ℂ) X q v‖^2 := by rw [← real_inner_self_eq_norm_sq];rfl
    rw [form,induced,Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg _)),Real.sqrt_inv,
      Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _),div_eq_inv_mul]
  refine ⟨g,form,radial_metric_complete_of_regular_plaque_disks g
    ((A.intrinsicLeaf_position_immersion regular).1.of_le (by simp)) away speed (isClosed_closure (s:=A.leaf x)) (fun q=>subset_closure q.mem_leaf) ?_⟩
  intro z hz nz
  have ns:z∉S := fun h=>nz (isolated ⟨hz,h⟩)
  obtain ⟨η,ep,d,dp,c,cp,small,disks⟩:=
    all_secondary_regular_leaves_near_each_spatially_curvature_regular_point_of_the_translated_material_have_a_uniform_intrinsic_disk_barrier finer A ns (bounded z ns)
  refine ⟨η,c*(d/2),ep,mul_pos cp (half_pos dp),?_⟩
  intro p near
  obtain ⟨P,onLeaf,lower⟩:=disks (X p) (inside p).1 near
  obtain ⟨f,cf,op,inc,barrier⟩:=A.intrinsicLeaf_disk_barrier regular p P dp small onLeaf lower
  exact ⟨d/2,f,cf,op,inc,barrier⟩

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.SecondaryBlowdownAtlas.single_accumulation_intrinsicLeaf_radial_complete
