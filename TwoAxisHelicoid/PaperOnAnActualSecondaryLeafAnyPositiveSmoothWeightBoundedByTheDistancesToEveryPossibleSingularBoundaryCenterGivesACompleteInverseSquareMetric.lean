import TwoAxisHelicoid.PaperHalfspaceBoundaryMetric
import TwoAxisHelicoid.PaperEveryCompletePositiveSecondaryLeafOfAMovingOriginalZoomWhoseOnlyPossibleSingularAccumulationIsItsOriginHasACompleteIntrinsicInverseSquaredRadiusMetric
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem SecondaryBlowdownAtlas.a_missing_secondary_spatial_center_gives_an_exact_physical_radial_metric_and_its_speed
    {s:PaperSurface}{c:ℕ→s.carrier} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:SecondaryBlowdownAtlas s c a l S L) {x:E3} (reg:x∈L \ S) {o:E3} (missing:o∉A.leaf x) :
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    letI:=A.intrinsicLeaf_isManifold reg
    let X:=fun q:IntrinsicSecondaryLeaf A x=>q.position-o
    ∃ g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicSecondaryLeaf A x),
      (∀ q v w,g.inner q v w=(‖X q‖^2)⁻¹*(A.intrinsicLeafInducedMetric reg).inner q v w) ∧
      ∀ q v,Real.sqrt (g.inner q v v)=‖mvfderiv 𝓘(ℝ,ℂ) X q v‖/‖X q‖ := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let P:=IntrinsicSecondaryLeaf.position (A:=A) (x:=x)
  let X:=fun q:IntrinsicSecondaryLeaf A x=>P q-o
  have sp:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ P:=(A.intrinsicLeaf_position_immersion reg).1
  have sx:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X:=sp.sub contMDiff_const
  have away (q:IntrinsicSecondaryLeaf A x):X q≠0:=by
    intro hz
    exact missing ((sub_eq_zero.mp hz) ▸ q.mem_leaf)
  let f:=fun q:IntrinsicSecondaryLeaf A x=> -Real.log ‖X q‖
  have sf:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ f:=by
    intro q
    have germ:ContDiffAt ℝ ∞ (fun y:E3=> -Real.log ‖y‖) (X q):=
      ((contDiffAt_id.norm ℝ (away q)).log (norm_ne_zero_iff.mpr (away q))).neg
    exact germ.contMDiffAt.comp q (sx q)
  let g:=conformalMetricOfContDiff (A.intrinsicLeafInducedMetric reg) f sf
  have form (q:IntrinsicSecondaryLeaf A x) (v w:TangentSpace 𝓘(ℝ,ℂ) q):
      g.inner q v w=(‖X q‖^2)⁻¹*(A.intrinsicLeafInducedMetric reg).inner q v w:=by
    rw [conformalMetricOfContDiff_inner]
    change Real.exp (2*(-Real.log ‖X q‖))*_=(‖X q‖^2)⁻¹*_
    rw [two_mul,Real.exp_add,Real.exp_neg,Real.exp_log (norm_pos_iff.mpr (away q)),sq,mul_inv]
  refine ⟨g,form,?_⟩
  intro q v
  have der:mvfderiv 𝓘(ℝ,ℂ) X q=mvfderiv 𝓘(ℝ,ℂ) P q:=by
    change mvfderiv 𝓘(ℝ,ℂ) (P-(fun _=>o)) q=_
    rw [mvfderiv_sub ((sp q).mdifferentiableAt (by simp)) mdifferentiableAt_const,mvfderiv_const,sub_zero]
  have induced:(A.intrinsicLeafInducedMetric reg).inner q v v=‖mvfderiv 𝓘(ℝ,ℂ) P q v‖^2:=by
    rw [← real_inner_self_eq_norm_sq]
    rfl
  rw [form,induced,der,Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg _)),Real.sqrt_inv,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _),div_eq_inv_mul]


/-- A positive smooth reciprocal weight no larger than the physical
distance to each possible boundary singularity makes the genuine induced
metric complete after inverse-square rescaling. -/
theorem SecondaryBlowdownAtlas.a_positive_smooth_weight_dominated_by_every_missing_boundary_radius_has_a_complete_inverse_squared_physical_metric
    {s:PaperSurface}{c:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop){S:Set E3}
    (A:SecondaryBlowdownAtlas s c b l S (secondaryMaterialTrace s c b l)){x:E3}(reg:x∈secondaryMaterialTrace s c b l\S)
    (bounded:∀y∉S,∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,
      dist (coordinateToEuclidean (centeredCurvatureDilation s.position (c i) (b i) p)) y<R →
        surfaceCurvatureScale (centeredCurvatureDilation s.position (c i) (b i)) p≤B)
    {B:Set E3}(base:B.Nonempty)(boundary:closure (A.leaf x)∩S⊆B):
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    letI:=A.intrinsicLeaf_isManifold reg
    letI:=A.intrinsicLeaf_hausdorff reg
    letI:=(A.intrinsicLeaf_countability reg).1
    ∀h:IntrinsicSecondaryLeaf A x→ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ h →
      (∀p,0<h p) → (∀o∈B,∀p,h p≤‖p.position-o‖) →
      ∃k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicSecondaryLeaf A x),RiemannianMetricComplete k ∧
        ∀q v w,k.inner q v w=((h q)^2)⁻¹*(A.intrinsicLeafInducedMetric reg).inner q v w := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  let _:=A.intrinsicLeaf_pathConnected reg
  intro h sh pos radius
  let X:=IntrinsicSecondaryLeaf.position (A:=A) (x:=x)
  let g:=A.intrinsicLeafInducedMetric reg
  let F:=fun q=> -Real.log (h q)
  have sx:=(A.intrinsicLeaf_position_immersion reg).1
  have sf:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ F:=by
    intro q
    have lg:ContDiffAt ℝ ∞ Real.log (h q):=Real.contDiffAt_log.mpr (pos q).ne'
    exact (lg.contMDiffAt.comp q (sh q)).neg
  let k:=conformalMetricOfContDiff g F sf
  have form(q:IntrinsicSecondaryLeaf A x)(v w:TangentSpace 𝓘(ℝ,ℂ) q):
      k.inner q v w=(h q^2)⁻¹*g.inner q v w:=by
    rw [conformalMetricOfContDiff_inner]
    change Real.exp (2*(-Real.log (h q)))*_=(h q^2)⁻¹*_
    rw [two_mul,Real.exp_add,Real.exp_neg,Real.exp_log (pos q),sq,mul_inv]
  have away(o:E3)(ob:o∈B)(q:IntrinsicSecondaryLeaf A x):X q-o≠0:=norm_pos_iff.mp ((pos q).trans_le (radius o ob q))
  refine ⟨k,complete_metric_of_all_boundary_centers k X base away ?_ ?_,form⟩
  · intro z bz
    have miss:z∉A.leaf x:=fun hz=>away z bz ⟨z,hz⟩ (sub_self z)
    let Y:=fun q:IntrinsicSecondaryLeaf A x=>X q-z
    obtain ⟨u,uf,us⟩:=A.a_missing_secondary_spatial_center_gives_an_exact_physical_radial_metric_and_its_speed reg miss
    have sm:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) 1 Y:=(sx.sub contMDiff_const).of_le (by simp)
    obtain ⟨lr,la⟩:=intrinsic_radial_coordinates_lipschitz u sm (away z bz) us
    have le(q:IntrinsicSecondaryLeaf A x)(v:TangentSpace 𝓘(ℝ,ℂ) q):u.inner q v v≤k.inner q v v:=by
      rw [uf,form]
      apply mul_le_mul_of_nonneg_right (inv_anti₀ (sq_pos_of_pos (pos q)) (pow_le_pow_left₀ (pos q).le (radius z bz q) 2))
      by_cases hv:v=0
      · simp [hv]
      · exact (g.pos q v hv).le
    exact ⟨intrinsic_lipschitz_one_of_larger_metric u k le _ lr,intrinsic_lipschitz_one_of_larger_metric u k le _ la⟩
  · intro z hz outsideB
    have inc:range X⊆A.leaf x:=by rintro _ ⟨q,rfl⟩;exact q.mem_leaf
    have ns:z∉S:=fun zs=>outsideB (boundary ⟨closure_mono inc hz,zs⟩)
    obtain ⟨η,ep,d,dp,C,cp,small,disks⟩:=all_secondary_regular_leaves_near_each_spatially_curvature_regular_point_of_the_translated_material_have_a_uniform_intrinsic_disk_barrier finer A ns (bounded z ns)
    refine ⟨η,C*(d/2),ep,mul_pos cp (half_pos dp),?_⟩
    intro p near
    obtain ⟨P,onLeaf,lower⟩:=disks (X p) (A.leaf_subset_regular reg p.mem_leaf).1 near
    obtain ⟨f,cf,op,inc,barrier⟩:=A.intrinsicLeaf_disk_barrier reg p P dp small onLeaf lower
    exact ⟨d/2,f,cf,op,inc,barrier⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SecondaryBlowdownAtlas.a_missing_secondary_spatial_center_gives_an_exact_physical_radial_metric_and_its_speed
#print axioms TwoAxisHelicoid.Paper.SecondaryBlowdownAtlas.a_positive_smooth_weight_dominated_by_every_missing_boundary_radius_has_a_complete_inverse_squared_physical_metric
