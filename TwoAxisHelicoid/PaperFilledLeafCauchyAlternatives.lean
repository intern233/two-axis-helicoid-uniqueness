import TwoAxisHelicoid.PaperRawFilledLeafPlanarity
import TwoAxisHelicoid.PaperActualLeafCauchyEnds
import TwoAxisHelicoid.PaperFilledLeafRegularEmbedding
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {x:E3} (reg:x∈L \ S)
/-- The intrinsic distance of the genuine first fundamental form dominates
the Euclidean chord distance, including for a recurrent regular leaf. -/
theorem BlowdownRegularAtlas.filled_leaf_position_nonexpanding :
    letI:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
    letI:=(A.removableLeafChartCore finer regular reg).toChartedSpace
    letI:=A.removableLeaf_isManifold finer regular reg
    letI:=A.removableLeaf_hausdorff finer regular reg
    letI:=(A.removableLeaf_connected_countable finer regular reg).1
    letI:=intrinsicSurfaceMetric (A.removableLeafInducedMetric finer regular reg)
    LipschitzWith 1 (@RemovableLeafPoint.position (A.leaf x) S) := by
  let _:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
  let _:=(A.removableLeafChartCore finer regular reg).toChartedSpace
  let _:=A.removableLeaf_isManifold finer regular reg
  let _:=A.removableLeaf_hausdorff finer regular reg
  let _:=(A.removableLeaf_connected_countable finer regular reg).1
  let g:=A.removableLeafInducedMetric finer regular reg
  let _:=intrinsicSurfaceMetric g
  let _ : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ):(RemovableLeafPoint (A.leaf x) S)→Type _) := ⟨g.toRiemannianMetric⟩
  let X:=@RemovableLeafPoint.position (A.leaf x) S
  intro p q
  simp only [ENNReal.coe_one,one_mul,intrinsicSurfaceMetric_edist]
  apply edist_le_riemannianEDist_of_differential_bound ((A.removableLeaf_position_immersion finer regular reg).1.of_le (by simp)) _ p q
  intro y v
  have eq:‖v‖=Real.sqrt (g.inner y v v) := norm_eq_sqrt_real_inner v
  rw [eq]
  have eq2:g.inner y v v=‖mvfderiv 𝓘(ℝ,ℂ) X y v‖^2 := by rw [← real_inner_self_eq_norm_sq];rfl
  rw [eq2,Real.sqrt_sq (norm_nonneg _)]

/-- The filled leaf still has the same Euclidean closure as its regular
part. Points added in the intrinsic atlas are actual limits in space. -/
theorem BlowdownRegularAtlas.filled_leaf_position_mem_regular_closure
    (p:RemovableLeafPoint (A.leaf x) S) : p.position∈closure (A.leaf x) := by
  rcases p.lies with inside|⟨_,disk⟩
  · exact subset_closure inside
  obtain ⟨Y,v,hv,hy,_,near⟩:=disk.harmonic_chart
  have cy:ContinuousAt Y v:=(analyticAt_pi_iff.mpr (fun k=>_root_.HarmonicAt.analyticAt (hy.self_of_nhds.1 k))).continuousAt
  have cn:ContinuousAt (coordinateToEuclidean ∘ Y) v:=coordinateToEuclidean.continuous.continuousAt.comp cy
  rw [←hv]
  apply isClosed_closure.mem_of_tendsto (cn.tendsto.mono_left (nhdsWithin_le_nhds (s:=({v}:Set ℂ)ᶜ)))
  filter_upwards [nhdsWithin_le_nhds near,self_mem_nhdsWithin] with w hw off
  exact subset_closure (hw off)

/-- A Cauchy sequence cannot escape the filled leaf at a regular point
of the raw spatial blowdown. This allows an arbitrary singular accumulation
set and any number of intrinsically discrete filled points. -/
theorem BlowdownRegularAtlas.filled_leaf_cauchy_alternative
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V) :
    letI:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
    letI:=(A.removableLeafChartCore finer regular reg).toChartedSpace
    letI:=A.removableLeaf_isManifold finer regular reg
    letI:=A.removableLeaf_hausdorff finer regular reg
    letI:=(A.removableLeaf_connected_countable finer regular reg).1
    letI:=intrinsicSurfaceMetric (A.removableLeafInducedMetric finer regular reg)
    ∀ u:ℕ→RemovableLeafPoint (A.leaf x) S,CauchySeq u → ∃ z∈closure (A.leaf x),
      Tendsto (fun n=>(u n).position) atTop (𝓝 z) ∧
      (z∈S ∨ ∃ p:RemovableLeafPoint (A.leaf x) S,Tendsto u atTop (𝓝 p)) := by
  let _:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
  let _:=(A.removableLeafChartCore finer regular reg).toChartedSpace
  let _:=A.removableLeaf_isManifold finer regular reg
  let _:=A.removableLeaf_hausdorff finer regular reg
  let _:=(A.removableLeaf_connected_countable finer regular reg).1
  let g:=A.removableLeafInducedMetric finer regular reg
  let _:=intrinsicSurfaceMetric g
  let X:=@RemovableLeafPoint.position (A.leaf x) S
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let i:=IntrinsicBlowdownLeaf.toRemovable (A:=A) (x:=x)
  have ei:=A.regularLeaf_openEmbedding_in_removableLeaf finer regular reg
  intro u cu
  have lip:=A.filled_leaf_position_nonexpanding finer regular reg
  obtain ⟨z,conv⟩:=cauchySeq_tendsto_of_complete (lip.uniformContinuous.comp_cauchySeq cu)
  refine ⟨z,isClosed_closure.mem_of_tendsto conv (Eventually.of_forall (fun n=>A.filled_leaf_position_mem_regular_closure (u n))),conv,?_⟩
  by_cases ns:z∈S
  · exact Or.inl ns
  right
  apply cauchy_converges_in_regular_plaque X cu (z:=z) _ (intrinsicSurfaceMetric_short_paths g)
  · obtain ⟨η,d,c,C,ep,dp,small,cp,_,disks⟩:=raw_regular_leaves_have_uniform_embedded_closed_disks finer A ns (regular z ns) hits outside
    obtain ⟨t,tp,off⟩:=Metric.mem_nhds_iff.mp (A.closedS.isOpen_compl.mem_nhds ns)
    refine ⟨min η t,c*(d/2),lt_min ep tp,mul_pos cp (half_pos dp),?_⟩
    intro p near
    have dist:dist (X p) z<t:=near.trans_le (min_le_right _ _)
    have inside:p.position∈A.leaf x:=p.lies.resolve_right (fun h=>off (show X p∈ball z t from dist) h.1)
    let q:IntrinsicBlowdownLeaf A x:=⟨p.position,inside⟩
    obtain ⟨P,_,onLeaf,chords,_⟩:=disks (X p) (A.leaf_subset_regular reg inside).1 (near.trans_le (min_le_left _ _))
    obtain ⟨f,cf,op,inc,fence⟩:=A.intrinsicLeaf_disk_barrier reg q P dp small onLeaf (by
      intro w hw
      have h:=(chords w hw 0 (mem_closedBall_self dp.le)).1
      rw [P.center] at h
      exact h)
    refine ⟨d/2,i ∘ f,ei.continuous.comp_continuousOn cf,?_,?_,fence⟩
    · rw [Set.image_comp]
      exact ei.isOpenMap _ op
    · obtain ⟨v,hv,eq⟩:=inc
      exact ⟨v,hv,(congrArg i eq).trans (RemovableLeafPoint.ext rfl)⟩
  · exact physical_tubes_of_lipschitz_coordinates lip conv (continuousAt_id (x:=z))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.filled_leaf_position_nonexpanding
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.filled_leaf_position_mem_regular_closure
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.filled_leaf_cauchy_alternative
