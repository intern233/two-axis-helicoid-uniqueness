import TwoAxisHelicoid.PaperIntrinsicSecondaryLeavesOfActualTranslatedOriginalDisksArePathConnectedHausdorffSmoothSurfacesWithGenuineRegularHarmonicConformalCharts
import TwoAxisHelicoid.PaperActualLeafSmoothManifold
import TwoAxisHelicoid.ImmersionAtlasMap
import TwoAxisHelicoid.EuclideanChartNormalEnergy
import TwoAxisHelicoid.PaperActualLeafInducedMetric
import TwoAxisHelicoid.PaperActualLeafIntrinsicConnected
import TwoAxisHelicoid.PaperConnectedLeafSigmaCompact
import TwoAxisHelicoid.IntrinsicSurfaceMetric
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Conformal.OfContDiff
import TwoAxisHelicoid.PaperActualLeafRadialMetric
import TwoAxisHelicoid.PaperRadialObservableDistance
import TwoAxisHelicoid.PaperActualLeafOpenCharts

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {s:PaperSurface} {centers:ℕ→s.carrier} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:SecondaryBlowdownAtlas s centers a l S L) {x:E3} (regular:x∈L\S)

/-- The position on the intrinsic leaf is a smooth immersion in the
ordinary manifold sense, even when the leaf is not closed in space. -/
theorem SecondaryBlowdownAtlas.intrinsicLeaf_position_immersion :
    letI := A.intrinsicLeafTopology regular
    letI := A.intrinsicLeafChartedSpace regular
    let X:=IntrinsicSecondaryLeaf.position (A:=A) (x:=x)
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X ∧ ∀ q,Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X q) := by
  let _ := A.intrinsicLeafTopology regular
  let _ := A.intrinsicLeafChartedSpace regular
  let X:=IntrinsicSecondaryLeaf.position (A:=A) (x:=x)
  let Y:=IntrinsicSecondaryLeaf.cartesian A (x:=x)
  have global : Continuous X := A.intrinsicLeaf_position_continuous regular
  have edata (q:IntrinsicSecondaryLeaf A x) :
      RegularImmersionChart X (chartAt ℂ q) := by
    let e:=chartAt ℂ q
    intro z hz
    obtain ⟨sf,inj⟩ := (A.intrinsicLeaf_chart_geometry regular e (chart_mem_atlas ℂ q)).1 z hz
    have eq : X ∘ e.symm=coordinateToEuclidean ∘ (Y ∘ e.symm) := by
      funext w
      exact (surfaceEuclidean_toCartesian (X (e.symm w))).symm
    rw [eq]
    refine ⟨coordinateToEuclidean.contDiff.contDiffAt.comp z sf,?_⟩
    rw [fderiv_comp z coordinateToEuclidean.differentiableAt (sf.differentiableAt (by simp)),
        coordinateToEuclidean.fderiv]
    exact surfaceCartesianEquiv.symm.injective.comp inj
  constructor
  · intro q
    have hz:chartAt ℂ q q∈(chartAt ℂ q).target := (chartAt ℂ q).map_source (mem_chart_source ℂ q)
    apply contMDiffAt_iff.mpr
    refine ⟨global.continuousAt,?_⟩
    simpa only [mfld_simps] using! (edata q _ hz).1.contDiffWithinAt (s:=range 𝓘(ℝ,ℂ))
  · intro q
    let e:=chartAt ℂ q
    obtain ⟨sf,inj⟩ := edata q _ (e.map_source (mem_chart_source ℂ q))
    have hd := (sf.differentiableAt (by simp)).hasFDerivAt
    have D : HasMFDerivAt 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X q (fderiv ℝ (X ∘ e.symm) (e q)) := by
      refine ⟨global.continuousAt,?_⟩
      simpa only [e,writtenInExtChartAt,mfld_simps] using! hd.hasFDerivWithinAt (s:=range 𝓘(ℝ,ℂ))
    rw [D.mfderiv]
    exact inj

/-- First fundamental form on the actual leaf, induced by the spatial
inclusion. Both smoothness and injectivity of its differential are proved. -/
def SecondaryBlowdownAtlas.intrinsicLeafInducedMetric :
    letI := A.intrinsicLeafTopology regular
    letI := A.intrinsicLeafChartedSpace regular
    letI := A.intrinsicLeaf_isManifold regular
    SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicSecondaryLeaf A x) := by
  let _ := A.intrinsicLeafTopology regular
  let _ := A.intrinsicLeafChartedSpace regular
  let _ := A.intrinsicLeaf_isManifold regular
  let _ := A.intrinsicLeaf_hausdorff regular
  obtain ⟨sm,im⟩ := A.intrinsicLeaf_position_immersion regular
  exact euclideanMetric.pullback (IntrinsicSecondaryLeaf.position (A:=A) (x:=x)) sm im

end TwoAxisHelicoid.Paper
end

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {s:PaperSurface} {centers:ℕ→s.carrier} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:SecondaryBlowdownAtlas s centers a l S L) {x:E3} (regular:x∈L\S)

/-- Countability follows from the metric induced by the actual
immersion and intrinsic connectedness. -/
theorem SecondaryBlowdownAtlas.intrinsicLeaf_countability :
    letI := A.intrinsicLeafTopology regular
    SigmaCompactSpace (IntrinsicSecondaryLeaf A x) ∧ SecondCountableTopology (IntrinsicSecondaryLeaf A x) := by
  let _ := A.intrinsicLeafTopology regular
  let _ := A.intrinsicLeafChartedSpace regular
  let _ := A.intrinsicLeaf_isManifold regular
  let _ := A.intrinsicLeaf_hausdorff regular
  let _ := A.intrinsicLeaf_pathConnected regular
  let _ := intrinsicSurfaceMetric (A.intrinsicLeafInducedMetric regular)
  let _ := ChartedSpace.locallyCompactSpace ℂ (IntrinsicSecondaryLeaf A x)
  let sc:=sigmaCompact_of_connected_locallyCompact_paracompact (IntrinsicSecondaryLeaf A x)
  exact ⟨sc,ChartedSpace.secondCountable_of_sigmaCompact ℂ _⟩

/-- The radially rescaled leaf metric exists on every regular leaf when
the origin belongs to the singular set. Its coefficient is exactly the
inverse square physical radius. -/
theorem SecondaryBlowdownAtlas.intrinsicLeaf_radial_metric (atOrigin:(0:E3)∈S) :
    letI := A.intrinsicLeafTopology regular
    letI := A.intrinsicLeafChartedSpace regular
    letI := A.intrinsicLeaf_isManifold regular
    ∃ g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicSecondaryLeaf A x),∀ q v w,
      g.inner q v w=(‖q.position‖^2)⁻¹*(A.intrinsicLeafInducedMetric regular).inner q v w := by
  let _ := A.intrinsicLeafTopology regular
  let _ := A.intrinsicLeafChartedSpace regular
  let _ := A.intrinsicLeaf_isManifold regular
  let X:=IntrinsicSecondaryLeaf.position (A:=A) (x:=x)
  have away (q:IntrinsicSecondaryLeaf A x) : X q≠0 := fun hz=>
    (A.leaf_subset_regular regular q.mem_leaf).2 (by change X q∈S;rw [hz];exact atOrigin)
  let F:=fun q:IntrinsicSecondaryLeaf A x=>-Real.log ‖X q‖
  have sf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ F := by
    have sx := (A.intrinsicLeaf_position_immersion regular).1
    intro q
    have germ : ContDiffAt ℝ ∞ (fun y:E3=> -Real.log ‖y‖) (X q) :=
      ((contDiffAt_id.norm ℝ (away q)).log (norm_ne_zero_iff.mpr (away q))).neg
    exact germ.contMDiffAt.comp q (sx q)
  refine ⟨conformalMetricOfContDiff (A.intrinsicLeafInducedMetric regular) F sf,?_⟩
  intro q v w
  rw [conformalMetricOfContDiff_inner]
  change Real.exp (2*(-Real.log ‖X q‖))*_=(‖X q‖^2)⁻¹*_
  rw [two_mul,Real.exp_add,Real.exp_neg,Real.exp_log (norm_pos_iff.mpr (away q)),sq,mul_inv]

end TwoAxisHelicoid.Paper
end

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {s:PaperSurface} {centers:ℕ→s.carrier} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:SecondaryBlowdownAtlas s centers a l S L) {x:E3} (regular:x∈L\S)

/-- The Riemannian norm of a tangent vector of the regular leaf in the
radial metric is its actual infinitesimal Euclidean speed divided by
the physical radius. -/
theorem SecondaryBlowdownAtlas.intrinsicLeaf_radial_speed (atOrigin:(0:E3)∈S) :
    letI := A.intrinsicLeafTopology regular
    letI := A.intrinsicLeafChartedSpace regular
    letI := A.intrinsicLeaf_isManifold regular
    let X:=IntrinsicSecondaryLeaf.position (A:=A) (x:=x)
    ∃ g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicSecondaryLeaf A x), ∀ q v,
      Real.sqrt (g.inner q v v)=‖mvfderiv 𝓘(ℝ,ℂ) X q v‖/‖X q‖ := by
  let _ := A.intrinsicLeafTopology regular
  let _ := A.intrinsicLeafChartedSpace regular
  let _ := A.intrinsicLeaf_isManifold regular
  let _ := A.intrinsicLeaf_hausdorff regular
  let X:=IntrinsicSecondaryLeaf.position (A:=A) (x:=x)
  obtain ⟨g,form⟩ := A.intrinsicLeaf_radial_metric regular atOrigin
  refine ⟨g,?_⟩
  intro q v
  have induced : (A.intrinsicLeafInducedMetric regular).inner q v v =
      ‖mvfderiv 𝓘(ℝ,ℂ) X q v‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    rfl
  rw [form,induced,Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg _)),Real.sqrt_inv,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _),div_eq_inv_mul]

end TwoAxisHelicoid.Paper
end

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
open scoped Topology

variable {s:PaperSurface} {centers:ℕ→s.carrier} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:SecondaryBlowdownAtlas s centers a l S L) {x:E3} (regular:x∈L\S)

/-- A genuine regular disk with a uniform chord lower bound around its
center gives a compact disk in the leaf's intrinsic topology. We work
in its smaller concentric disk so its boundary stays in the same chart. -/
theorem SecondaryBlowdownAtlas.intrinsicLeaf_disk_barrier (p:IntrinsicSecondaryLeaf A x)
    (P:SecondaryRegularPatch s centers a l L p.position) {d c:ℝ} (dp:0<d) (small:d<1/4096)
    (onLeaf:∀ w∈closedBall (0:ℂ) d,coordinateToEuclidean (P.position w)∈A.leaf p.position)
    (lower:∀ w∈closedBall (0:ℂ) d,c*dist w 0≤dist (coordinateToEuclidean (P.position w)) p.position) :
    letI:=A.intrinsicLeafTopology regular
    ∃ f:ℂ→IntrinsicSecondaryLeaf A x, ContinuousOn f (closedBall 0 (d/2)) ∧
      IsOpen (f '' ball 0 (d/2)) ∧ p∈f '' ball 0 (d/2) ∧
      ∀ w:ℂ,dist w 0=d/2 → c*(d/2)≤dist (f w).position p.position := by
  classical
  let _ := A.intrinsicLeafTopology regular
  have same : A.leaf p.position=A.leaf x := by
    rcases A.leaf_eq_or_disjoint p.position x with h|h
    · exact h
    · exact (Set.disjoint_left.mp h (A.mem_leaf_self _) p.mem_leaf).elim
  have on (w:ℂ) (hw:w∈ball 0 d) : coordinateToEuclidean (P.position w)∈A.leaf x :=
    same ▸ onLeaf w (ball_subset_closedBall hw)
  let f : ℂ→IntrinsicSecondaryLeaf A x := fun w=>if h:w∈ball 0 d then ⟨_,on w h⟩ else p
  have form (w:ℂ) (hw:w∈ball 0 d) : (f w).position=coordinateToEuclidean (P.position w) := by simp only [f,dite_eq_left hw]
  have domain : ball (0:ℂ) d⊆ball 0 (1/4096) := ball_subset_ball small.le
  have inner : closedBall (0:ℂ) (d/2)⊆ball 0 d := closedBall_subset_ball (half_lt_self dp)
  have sub : ball (0:ℂ) (d/2)⊆ball 0 d := ball_subset_closedBall.trans inner
  have cont : ContinuousOn f (ball 0 d) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert A.intrinsicLeaf_patch_continuous regular P isOpen_ball domain on using 1
    ext w : 1
    exact IntrinsicSecondaryLeaf.ext (form w w.property)
  have eq : f '' ball 0 (d/2) =
      {q:IntrinsicSecondaryLeaf A x | q.position ∈ (fun w=>coordinateToEuclidean (P.position w)) '' ball 0 (d/2)} := by
    ext q
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w,hw,(form w (sub hw)).symm⟩
    · rintro ⟨w,hw,hq⟩
      exact ⟨w,hw,IntrinsicSecondaryLeaf.ext ((form w (sub hw)).trans hq)⟩
  refine ⟨f,cont.mono inner,?_,?_,?_⟩
  · rw [eq]
    exact A.intrinsicLeaf_open_patch regular P isOpen_ball (sub.trans domain) (fun w hw=>on w (sub hw))
  · have zero : (0:ℂ)∈ball 0 (d/2) := mem_ball_self (half_pos dp)
    exact ⟨0,zero,IntrinsicSecondaryLeaf.ext ((form 0 (sub zero)).trans P.center)⟩
  · intro w hw
    have incl : w∈closedBall (0:ℂ) (d/2) := mem_closedBall.mpr hw.le
    rw [form w (inner incl),← hw]
    exact lower _ (ball_subset_closedBall (inner incl))

end TwoAxisHelicoid.Paper
end

#print axioms TwoAxisHelicoid.Paper.SecondaryBlowdownAtlas.intrinsicLeaf_radial_speed
#print axioms TwoAxisHelicoid.Paper.SecondaryBlowdownAtlas.intrinsicLeaf_disk_barrier
