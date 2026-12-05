import TwoAxisHelicoid.PaperHalfspaceBoundaryMetric
import TwoAxisHelicoid.PaperLeafRadialCompleteAboutAnyPoint
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem BlowdownRegularAtlas.uniform_physical_barriers_outside_the_own_singular_boundary
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop){S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L){x:E3}(reg:x∈L\S)
    (bounded:∀z∉S,∃V∈𝓝 z,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀z∈L,∀V∈𝓝 z,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀z∉L,∃V∈𝓝 z,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {B:Set E3}(boundary:closure (A.leaf x)∩S⊆B):
    letI:=A.intrinsicLeafTopology reg
    let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
    ∀z∈closure (range X),z∉B→∃η b:ℝ,0<η ∧ 0<b ∧ ∀y:IntrinsicBlowdownLeaf A x,dist (X y) z<η →
      ∃(r:ℝ)(f:ℂ→IntrinsicBlowdownLeaf A x),ContinuousOn f (closedBall 0 r) ∧ IsOpen (f '' ball 0 r) ∧
        y∈f '' ball 0 r ∧ ∀w:ℂ,dist w 0=r→b≤dist (X (f w)) (X y):=by
  let _:=A.intrinsicLeafTopology reg
  intro X z hz outsideB
  have inc:range X⊆A.leaf x:=by rintro _ ⟨q,rfl⟩;exact q.mem_leaf
  have ns:z∉S:=fun zs=>outsideB (boundary ⟨closure_mono inc hz,zs⟩)
  obtain ⟨η,d,C,U,ep,dp,small,cp,_,disks⟩:=raw_regular_leaves_have_uniform_embedded_closed_disks finer A ns (bounded z ns) hits outside
  refine ⟨η,C*(d/2),ep,mul_pos cp (half_pos dp),?_⟩
  intro p near
  obtain ⟨Q,_,onLeaf,chords,_⟩:=disks (X p) (A.leaf_subset_regular reg p.mem_leaf).1 near
  obtain ⟨f,cf,op,inc,barrier⟩:=A.intrinsicLeaf_disk_barrier reg p Q dp small onLeaf (by
    intro w hw
    have h:=(chords w hw 0 (mem_closedBall_self dp.le)).1
    rw [Q.center] at h
    exact h)
  exact ⟨d/2,f,cf,op,inc,barrier⟩

/-- A positive smooth reciprocal weight no larger than the physical
distance to each possible boundary singularity makes the genuine induced
metric complete after inverse-square rescaling. -/
theorem BlowdownRegularAtlas.a_positive_smooth_weight_dominated_by_every_missing_boundary_radius_has_a_complete_inverse_squared_physical_metric
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop){S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L){x:E3}(reg:x∈L\S)
    (bounded:∀z∉S,∃V∈𝓝 z,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀z∈L,∀V∈𝓝 z,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀z∉L,∃V∈𝓝 z,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {B:Set E3}(base:B.Nonempty)(boundary:closure (A.leaf x)∩S⊆B):
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    letI:=A.intrinsicLeaf_isManifold reg
    letI:=A.intrinsicLeaf_hausdorff reg
    letI:=(A.intrinsicLeaf_countability reg).1
    ∀h:IntrinsicBlowdownLeaf A x→ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ h →
      (∀p,0<h p) → (∀o∈B,∀p,h p≤‖p.position-o‖) →
      ∃k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicBlowdownLeaf A x),RiemannianMetricComplete k ∧
        ∀q v w,k.inner q v w=((h q)^2)⁻¹*(A.intrinsicLeafInducedMetric reg).inner q v w := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  let _:=A.intrinsicLeaf_pathConnected reg
  intro h sh pos radius
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  let g:=A.intrinsicLeafInducedMetric reg
  let F:=fun q=> -Real.log (h q)
  have sx:=(A.intrinsicLeaf_position_immersion reg).1
  have sf:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ F:=by
    intro q
    have lg:ContDiffAt ℝ ∞ Real.log (h q):=Real.contDiffAt_log.mpr (pos q).ne'
    exact (lg.contMDiffAt.comp q (sh q)).neg
  let k:=conformalMetricOfContDiff g F sf
  have form(q:IntrinsicBlowdownLeaf A x)(v w:TangentSpace 𝓘(ℝ,ℂ) q):
      k.inner q v w=(h q^2)⁻¹*g.inner q v w:=by
    rw [conformalMetricOfContDiff_inner]
    change Real.exp (2*(-Real.log (h q)))*_=(h q^2)⁻¹*_
    rw [two_mul,Real.exp_add,Real.exp_neg,Real.exp_log (pos q),sq,mul_inv]
  have away(o:E3)(ob:o∈B)(q:IntrinsicBlowdownLeaf A x):X q-o≠0:=norm_pos_iff.mp ((pos q).trans_le (radius o ob q))
  refine ⟨k,complete_metric_of_all_boundary_centers k X base away ?_ ?_,form⟩
  · intro z bz
    have miss:z∉A.leaf x:=fun hz=>away z bz ⟨z,hz⟩ (sub_self z)
    let Y:=fun q:IntrinsicBlowdownLeaf A x=>X q-z
    obtain ⟨u,uf,us⟩:=A.intrinsicLeaf_radial_metric_about_missing_point reg miss
    have sm:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) 1 Y:=(sx.sub contMDiff_const).of_le (by simp)
    obtain ⟨lr,la⟩:=intrinsic_radial_coordinates_lipschitz u sm (away z bz) us
    have le(q:IntrinsicBlowdownLeaf A x)(v:TangentSpace 𝓘(ℝ,ℂ) q):u.inner q v v≤k.inner q v v:=by
      rw [uf,form]
      apply mul_le_mul_of_nonneg_right (inv_anti₀ (sq_pos_of_pos (pos q)) (pow_le_pow_left₀ (pos q).le (radius z bz q) 2))
      by_cases hv:v=0
      · simp [hv]
      · exact (g.pos q v hv).le
    exact ⟨intrinsic_lipschitz_one_of_larger_metric u k le _ lr,intrinsic_lipschitz_one_of_larger_metric u k le _ la⟩
  · exact A.uniform_physical_barriers_outside_the_own_singular_boundary finer reg bounded hits outside boundary
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.a_positive_smooth_weight_dominated_by_every_missing_boundary_radius_has_a_complete_inverse_squared_physical_metric

#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.uniform_physical_barriers_outside_the_own_singular_boundary
