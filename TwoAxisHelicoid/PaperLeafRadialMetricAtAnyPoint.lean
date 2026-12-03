import TwoAxisHelicoid.PaperActualLeafRadialMetric
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Radial geometry about an arbitrary missing spatial point: both the bilinear metric and every physical differential speed are computed with the actual Euclidean distance to that point. -/
theorem BlowdownRegularAtlas.intrinsicLeaf_radial_metric_about_missing_point
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L \ S) {o:E3} (missing:o∉A.leaf x) :
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    letI:=A.intrinsicLeaf_isManifold reg
    let X:=fun q:IntrinsicBlowdownLeaf A x=>q.position-o
    ∃ g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicBlowdownLeaf A x),
      (∀ q v w,g.inner q v w=(‖X q‖^2)⁻¹*(A.intrinsicLeafInducedMetric reg).inner q v w) ∧
      ∀ q v,Real.sqrt (g.inner q v v)=‖mvfderiv 𝓘(ℝ,ℂ) X q v‖/‖X q‖ := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let P:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  let X:=fun q:IntrinsicBlowdownLeaf A x=>P q-o
  have sp:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ P:=(A.intrinsicLeaf_position_immersion reg).1
  have sx:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X:=sp.sub contMDiff_const
  have away (q:IntrinsicBlowdownLeaf A x):X q≠0:=by
    intro hz
    exact missing ((sub_eq_zero.mp hz) ▸ q.mem_leaf)
  let f:=fun q:IntrinsicBlowdownLeaf A x=> -Real.log ‖X q‖
  have sf:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ f:=by
    intro q
    have germ:ContDiffAt ℝ ∞ (fun y:E3=> -Real.log ‖y‖) (X q):=
      ((contDiffAt_id.norm ℝ (away q)).log (norm_ne_zero_iff.mpr (away q))).neg
    exact germ.contMDiffAt.comp q (sx q)
  let g:=conformalMetricOfContDiff (A.intrinsicLeafInducedMetric reg) f sf
  have form (q:IntrinsicBlowdownLeaf A x) (v w:TangentSpace 𝓘(ℝ,ℂ) q):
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

end TwoAxisHelicoid.Paper
