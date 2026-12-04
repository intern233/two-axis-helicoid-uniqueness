import TwoAxisHelicoid.PaperBoundaryCentersMetricCompleteness
import TwoAxisHelicoid.PaperLeafRadialCompleteAboutAnyPoint
import TwoAxisHelicoid.PaperLeafAffineHalfspacePlaneCover

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- In the open halfspace, all singular accumulation of this leaf may be
anywhere in its boundary plane. Dividing the physical metric by the square
of the height gives a complete metric on the whole leaf. -/
theorem BlowdownRegularAtlas.halfspace_boundary_complete_height_metric
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L\S)
    (T:E3→L[ℝ]ℝ) (o:E3) (unit:‖T‖≤1)
    (positive:∀ q:IntrinsicBlowdownLeaf A x,0<T (q.position-o))
    (boundary:∀ z∈closure (A.leaf x),z∈S→T (z-o)=0)
    (bounded:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V):
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    letI:=A.intrinsicLeaf_isManifold reg
    letI:=A.intrinsicLeaf_hausdorff reg
    letI:=(A.intrinsicLeaf_countability reg).1
    ∃ k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicBlowdownLeaf A x), RiemannianMetricComplete k ∧
      ∀ q v w,k.inner q v w=((T (q.position-o))^2)⁻¹*(A.intrinsicLeafInducedMetric reg).inner q v w := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  let _:=A.intrinsicLeaf_pathConnected reg
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  let g:=A.intrinsicLeafInducedMetric reg
  let h:=fun q=>T (X q-o)
  let F:=fun q=> -Real.log (h q)
  let B:Set E3:={z|T (z-o)=0}
  have sx:= (A.intrinsicLeaf_position_immersion reg).1
  have sh:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ h:=T.contDiff.contMDiff.comp (sx.sub contMDiff_const)
  have sf:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ F:=by
    intro q
    have lg : ContDiffAt ℝ ∞ Real.log (h q) := Real.contDiffAt_log.mpr (positive q).ne'
    exact (lg.contMDiffAt.comp q (sh q)).neg
  let k:=conformalMetricOfContDiff g F sf
  have form(q:IntrinsicBlowdownLeaf A x)(v w:TangentSpace 𝓘(ℝ,ℂ) q):
      k.inner q v w=(h q^2)⁻¹*g.inner q v w:=by
    rw [conformalMetricOfContDiff_inner]
    change Real.exp (2*(-Real.log (h q)))*_=(h q^2)⁻¹*_
    rw [two_mul,Real.exp_add,Real.exp_neg,Real.exp_log (positive q),sq,mul_inv]
  refine ⟨k,?_,form⟩
  have height_le (z:E3)(bz:z∈B)(q:IntrinsicBlowdownLeaf A x):h q≤‖X q-z‖:=by
    have eq:T (X q-z)=h q:=by
      rw [show X q-z=(X q-o)-(z-o) by abel,map_sub,bz,sub_zero]
    calc
      _ = ‖T (X q-z)‖ := by rw [eq,Real.norm_of_nonneg (positive q).le]
      _ ≤ ‖T‖*‖X q-z‖:=T.le_opNorm _
      _ ≤ 1*‖X q-z‖:=mul_le_mul_of_nonneg_right unit (norm_nonneg _)
      _ = _:=one_mul _
  have away (z:E3)(bz:z∈B)(q:IntrinsicBlowdownLeaf A x):X q-z≠0:=
    norm_pos_iff.mp ((positive q).trans_le (height_le z bz q))
  have base:B.Nonempty:=⟨o,by simp [B]⟩
  refine complete_metric_of_all_boundary_centers k X base away ?_ ?_
  · intro z bz
    have miss:z∉A.leaf x:=fun hz=>away z bz ⟨z,hz⟩ (sub_self z)
    let Y:=fun q:IntrinsicBlowdownLeaf A x=>X q-z
    obtain ⟨u,uf,us⟩:=A.intrinsicLeaf_radial_metric_about_missing_point reg miss
    have sm:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) 1 Y:=(sx.sub contMDiff_const).of_le (by simp)
    obtain ⟨lr,la⟩:=intrinsic_radial_coordinates_lipschitz u sm (away z bz) us
    have le(q:IntrinsicBlowdownLeaf A x)(v:TangentSpace 𝓘(ℝ,ℂ) q):u.inner q v v≤k.inner q v v:=by
      rw [uf,form]
      apply mul_le_mul_of_nonneg_right (inv_anti₀ (sq_pos_of_pos (positive q))
        (pow_le_pow_left₀ (positive q).le (height_le z bz q) 2))
      by_cases hv:v=0
      · simp [hv]
      · exact (g.pos q v hv).le
    exact ⟨intrinsic_lipschitz_one_of_larger_metric u k le _ lr,intrinsic_lipschitz_one_of_larger_metric u k le _ la⟩
  · intro z hz outsideB
    have inc:range X⊆A.leaf x:=by rintro _ ⟨q,rfl⟩;exact q.mem_leaf
    have ns:z∉S:=fun hi=>outsideB (boundary z (closure_mono inc hz) hi)
    obtain ⟨η,d,c,C,ep,dp,small,cp,_,disks⟩:=
      raw_regular_leaves_have_uniform_embedded_closed_disks finer A ns (bounded z ns) hits outside
    refine ⟨η,c*(d/2),ep,mul_pos cp (half_pos dp),?_⟩
    intro p near
    obtain ⟨P,_,onLeaf,chords,_⟩:=disks (X p) (A.leaf_subset_regular reg p.mem_leaf).1 near
    obtain ⟨f,cf,op,inc,barrier⟩:=A.intrinsicLeaf_disk_barrier reg p P dp small onLeaf (by
      intro w hw
      have e:=(chords w hw 0 (mem_closedBall_self dp.le)).1
      rw [P.center] at e
      exact e)
    exact ⟨d/2,f,cf,op,inc,barrier⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.halfspace_boundary_complete_height_metric
