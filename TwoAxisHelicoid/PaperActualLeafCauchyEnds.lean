import TwoAxisHelicoid.PaperIntrinsicLeafDiskBarrier
import TwoAxisHelicoid.PaperRawRegularUniformLeafDisks
import TwoAxisHelicoid.PaperActualLeafRadialSpeed
import TwoAxisHelicoid.PaperCauchyRegularPlaque
import TwoAxisHelicoid.PaperIntrinsicRiemannianShortPaths
import TwoAxisHelicoid.PaperRadialPhysicalTubes

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
  (A:BlowdownRegularAtlas s a l S L) {x:E3} (regular:x∈L\S)

/-- The intrinsic distance of the genuine first fundamental form dominates
the Euclidean chord distance, including for a recurrent regular leaf. -/
theorem BlowdownRegularAtlas.intrinsicLeaf_position_nonexpanding :
    letI:=A.intrinsicLeafTopology regular
    letI:=A.intrinsicLeafChartedSpace regular
    letI:=A.intrinsicLeaf_isManifold regular
    letI:=A.intrinsicLeaf_hausdorff regular
    letI:=A.intrinsicLeaf_pathConnected regular
    letI:=intrinsicSurfaceMetric (A.intrinsicLeafInducedMetric regular)
    LipschitzWith 1 (IntrinsicBlowdownLeaf.position (A:=A) (x:=x)) := by
  let _:=A.intrinsicLeafTopology regular
  let _:=A.intrinsicLeafChartedSpace regular
  let _:=A.intrinsicLeaf_isManifold regular
  let _:=A.intrinsicLeaf_hausdorff regular
  let _:=A.intrinsicLeaf_pathConnected regular
  let g:=A.intrinsicLeafInducedMetric regular
  let _:=intrinsicSurfaceMetric g
  let _ : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ):(IntrinsicBlowdownLeaf A x)→Type _) := ⟨g.toRiemannianMetric⟩
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  intro p q
  simp only [ENNReal.coe_one,one_mul,intrinsicSurfaceMetric_edist]
  apply edist_le_riemannianEDist_of_differential_bound ((A.intrinsicLeaf_position_immersion regular).1.of_le (by simp)) _ p q
  intro y v
  have eq:‖v‖=Real.sqrt (g.inner y v v) := norm_eq_sqrt_real_inner v
  rw [eq]
  have eq2:g.inner y v v=‖mvfderiv 𝓘(ℝ,ℂ) X y v‖^2 := by rw [← real_inner_self_eq_norm_sq];rfl
  rw [eq2,Real.sqrt_sq (norm_nonneg _)]

/-- A finite-distance end of an actual regular leaf can limit only to
the singular set of the blowdown. This statement permits arbitrary
singular sets, including sets meeting the closure of other portions of
the same leaf. -/
theorem BlowdownRegularAtlas.intrinsicLeaf_cauchy_ends_only_at_singularities
    (finer:(l:Filter ℕ)≤atTop)
    (bounded:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V) :
    letI:=A.intrinsicLeafTopology regular
    letI:=A.intrinsicLeafChartedSpace regular
    letI:=A.intrinsicLeaf_isManifold regular
    letI:=A.intrinsicLeaf_hausdorff regular
    letI:=A.intrinsicLeaf_pathConnected regular
    letI:=intrinsicSurfaceMetric (A.intrinsicLeafInducedMetric regular)
    ∀ u:ℕ→IntrinsicBlowdownLeaf A x,CauchySeq u → ∃ z∈L,
      Tendsto (fun n=>(u n).position) atTop (𝓝 z) ∧
      (z∈S ∨ ∃ p:IntrinsicBlowdownLeaf A x,Tendsto u atTop (𝓝 p)) := by
  let _:=A.intrinsicLeafTopology regular
  let _:=A.intrinsicLeafChartedSpace regular
  let _:=A.intrinsicLeaf_isManifold regular
  let _:=A.intrinsicLeaf_hausdorff regular
  let _:=A.intrinsicLeaf_pathConnected regular
  let g:=A.intrinsicLeafInducedMetric regular
  let _:=intrinsicSurfaceMetric g
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  have inside (q:IntrinsicBlowdownLeaf A x) : X q∈L\S := A.leaf_subset_regular regular q.mem_leaf
  intro u cu
  have lip:=A.intrinsicLeaf_position_nonexpanding regular
  obtain ⟨z,conv⟩:=cauchySeq_tendsto_of_complete (lip.uniformContinuous.comp_cauchySeq cu)
  have zl:z∈L:=A.closedL.mem_of_tendsto conv (Eventually.of_forall fun n=>(inside (u n)).1)
  refine ⟨z,zl,conv,?_⟩
  by_cases ns:z∈S
  · exact Or.inl ns
  right
  apply cauchy_converges_in_regular_plaque X cu (z:=z) _ (intrinsicSurfaceMetric_short_paths g)
  · obtain ⟨η,d,c,C,ep,dp,small,cp,_,disks⟩ :=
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
  · exact physical_tubes_of_lipschitz_coordinates lip conv (continuousAt_id (x:=z))

end TwoAxisHelicoid.Paper
