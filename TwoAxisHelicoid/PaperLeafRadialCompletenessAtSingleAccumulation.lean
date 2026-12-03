import TwoAxisHelicoid.PaperRegularPlaqueRadialCompleteness
import TwoAxisHelicoid.PaperActualLeafRadialSpeed
import TwoAxisHelicoid.PaperIntrinsicLeafDiskBarrier
import TwoAxisHelicoid.PaperRawRegularUniformLeafDisks

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold
open DifferentialGeometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- A leaf whose only possible singular accumulation is the origin has a complete radially rescaled metric, even when other leaves reach other singular points. -/
theorem BlowdownRegularAtlas.single_accumulation_intrinsicLeaf_radial_complete
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) {x:E3} (regular:x∈L\S)
    (atOrigin:(0:E3)∈S) (isolated:closure (A.leaf x) ∩ S⊆{0})
    (bounded:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V) :
    letI := A.intrinsicLeafTopology regular
    letI := A.intrinsicLeafChartedSpace regular
    letI := A.intrinsicLeaf_isManifold regular
    letI := A.intrinsicLeaf_hausdorff regular
    letI := (A.intrinsicLeaf_countability regular).1
    ∃ g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicBlowdownLeaf A x),
      (∀ q v w,g.inner q v w=(‖q.position‖^2)⁻¹*(A.intrinsicLeafInducedMetric regular).inner q v w) ∧
      DifferentialGeometry.RiemannianMetricComplete g := by
  let _ := A.intrinsicLeafTopology regular
  let _ := A.intrinsicLeafChartedSpace regular
  let _ := A.intrinsicLeaf_isManifold regular
  let _ := A.intrinsicLeaf_hausdorff regular
  let _ := (A.intrinsicLeaf_countability regular).1
  let _ := A.intrinsicLeaf_pathConnected regular
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  have inside (q:IntrinsicBlowdownLeaf A x) : X q∈L\S := A.leaf_subset_regular regular q.mem_leaf
  have away (q:IntrinsicBlowdownLeaf A x) : X q ≠ 0 := fun eq => (inside q).2 (eq ▸ atOrigin)
  obtain ⟨g,form⟩ := A.intrinsicLeaf_radial_metric regular atOrigin
  have speed (q:IntrinsicBlowdownLeaf A x) (v:TangentSpace 𝓘(ℝ,ℂ) q) :
      Real.sqrt (g.inner q v v)=‖mvfderiv 𝓘(ℝ,ℂ) X q v‖/‖X q‖ := by
    have induced : (A.intrinsicLeafInducedMetric regular).inner q v v =
        ‖mvfderiv 𝓘(ℝ,ℂ) X q v‖^2 := by rw [← real_inner_self_eq_norm_sq];rfl
    rw [form,induced,Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg _)),Real.sqrt_inv,
      Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _),div_eq_inv_mul]
  refine ⟨g,form,radial_metric_complete_of_regular_plaque_disks g
    ((A.intrinsicLeaf_position_immersion regular).1.of_le (by simp)) away speed (isClosed_closure (s:=A.leaf x)) (fun q=>subset_closure q.mem_leaf) ?_⟩
  intro z hz nz
  have ns:z∉S := fun h=>nz (isolated ⟨hz,h⟩)
  obtain ⟨η,d,c,C,ep,dp,small,cp,_,disks⟩ :=
    raw_regular_leaves_have_uniform_embedded_closed_disks finer A ns (bounded z ns) hits outside
  refine ⟨η,c*(d/2),ep,mul_pos cp (half_pos dp),?_⟩
  intro p near
  obtain ⟨P,_,onLeaf,chords,_⟩ := disks (X p) (inside p).1 near
  obtain ⟨f,cf,op,inc,barrier⟩ := A.intrinsicLeaf_disk_barrier regular p P dp small onLeaf (by
    intro w hw
    have h := (chords w hw 0 (mem_closedBall_self dp.le)).1
    rw [P.center] at h
    exact h)
  exact ⟨d/2,f,cf,op,inc,barrier⟩

end TwoAxisHelicoid.Paper
