import TwoAxisHelicoid.PaperRegularPlaqueRadialCompleteness
import TwoAxisHelicoid.PaperActualLeafRadialSpeed
import TwoAxisHelicoid.PaperLeafRadialMetricAtAnyPoint
import TwoAxisHelicoid.PaperIntrinsicLeafDiskBarrier
import TwoAxisHelicoid.PaperRawRegularUniformLeafDisks

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold
open DifferentialGeometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- For any fixed spatial point o outside the leaf, if every singular accumulation of this one leaf occurs at o, its induced metric divided by squared distance to o is complete. The other leaves and the rest of the ambient singular set are unrestricted. -/
theorem BlowdownRegularAtlas.single_point_accumulation_radial_complete
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) {x:E3} (regular:x∈L\S)
    (o:E3) (absent:o∉A.leaf x) (only:closure (A.leaf x) ∩ S⊆{o})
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
      (∀ q v w,g.inner q v w=(‖q.position-o‖^2)⁻¹*(A.intrinsicLeafInducedMetric regular).inner q v w) ∧
      DifferentialGeometry.RiemannianMetricComplete g := by
  let _ := A.intrinsicLeafTopology regular
  let _ := A.intrinsicLeafChartedSpace regular
  let _ := A.intrinsicLeaf_isManifold regular
  let _ := A.intrinsicLeaf_hausdorff regular
  let _ := (A.intrinsicLeaf_countability regular).1
  let _ := A.intrinsicLeaf_pathConnected regular
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  have inside (q:IntrinsicBlowdownLeaf A x) : X q∈L\S := A.leaf_subset_regular regular q.mem_leaf
  let T:=fun q:IntrinsicBlowdownLeaf A x=>X q-o
  have away (q:IntrinsicBlowdownLeaf A x):T q≠0:=fun hz=>absent ((sub_eq_zero.mp hz) ▸ q.mem_leaf)
  obtain ⟨g,form,speed⟩:=A.intrinsicLeaf_radial_metric_about_missing_point regular absent
  have sm:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ T:=(A.intrinsicLeaf_position_immersion regular).1.sub contMDiff_const
  let V: Set E3 := (fun z:E3=>z+o) ⁻¹' closure (A.leaf x)
  have closed:IsClosed V:=isClosed_closure.preimage (continuous_id.add continuous_const)
  have range (q:IntrinsicBlowdownLeaf A x):T q∈V:=by
    change X q-o+o∈closure (A.leaf x)
    rw [sub_add_cancel]
    exact subset_closure q.mem_leaf
  refine ⟨g,form,radial_metric_complete_of_regular_plaque_disks g (X:=T) (sm.of_le (by simp)) away speed closed range ?_⟩
  intro z hz nz
  have ns:z+o∉S:=by
    intro h
    have e:z+o=o:=only ⟨hz,h⟩
    exact nz (add_right_cancel (show z+o=0+o by simpa using e))
  obtain ⟨η,d,c,C,ep,dp,small,cp,_,disks⟩ :=
    raw_regular_leaves_have_uniform_embedded_closed_disks finer A ns (bounded (z+o) ns) hits outside
  refine ⟨η,c*(d/2),ep,mul_pos cp (half_pos dp),?_⟩
  intro p near
  have near':dist (X p) (z+o)<η:=by
    change dist (X p-o) z<η at near
    rw [dist_eq_norm] at near ⊢
    rwa [show X p-(z+o)=(X p-o)-z by abel]
  obtain ⟨P,_,onLeaf,chords,_⟩ := disks (X p) (inside p).1 near' 
  obtain ⟨f,cf,op,inc,barrier⟩ := A.intrinsicLeaf_disk_barrier regular p P dp small onLeaf (by
    intro w hw
    have h := (chords w hw 0 (mem_closedBall_self dp.le)).1
    rw [P.center] at h
    exact h)
  refine ⟨d/2,f,cf,op,inc,?_⟩
  intro w hw
  change c*(d/2)≤dist (X (f w)-o) (X p-o)
  rw [dist_eq_norm,show (X (f w)-o)-(X p-o)=X (f w)-X p by abel,←dist_eq_norm]
  exact barrier w hw

end TwoAxisHelicoid.Paper
