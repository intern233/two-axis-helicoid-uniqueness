import TwoAxisHelicoid.PaperRawDoubleEndTouchingDisk
import TwoAxisHelicoid.MinimalSurfaceGraphChart
import TwoAxisHelicoid.OrthogonalMeanCurvature
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Bundle Manifold Metric Complex Matrix
open scoped Topology ContDiff Manifold ENNReal NNReal Matrix

/-- Reparametrizing a genuine minimal immersion by any smooth local map
from the horizontal plane preserves vanishing of its coordinate mean curvature. -/
theorem zero_mean_curvature_after_lifting_parameter
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (Y : M → Fin 3 → ℝ) (H : ℂ → M) {z : ℂ}
    (sh : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ H z)
    (reg : RegularImmersionChart Y (chartAt ℂ (H z)))
    (mn : coordinateMeanCurvature (Y ∘ (chartAt ℂ (H z)).symm) ((chartAt ℂ (H z)) (H z))=0) :
    coordinateMeanCurvature (Y ∘ H) z = 0 := by
  let e := chartAt ℂ (H z)
  have member : H z ∈ e.source := mem_chart_source ℂ _
  have sY := (reg _ (e.map_source member)).1
  have se : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) 2 e (H z) :=
    (contMDiffOn_chart (I:=𝓘(ℝ,ℂ)) (n:=2) (x:=H z)).contMDiffAt (e.open_source.mem_nhds member)
  have sf : ContDiffAt ℝ 2 (e ∘ H) z := (contMDiffAt_iff_contDiffAt.mp (se.comp z (sh.of_le (by simp))))
  have germ : Y ∘ H =ᶠ[𝓝 z] (Y ∘ e.symm) ∘ (e ∘ H) := by
    filter_upwards [sh.continuousAt.eventually (e.open_source.mem_nhds member)] with v hv
    exact (congrArg Y (e.left_inv hv)).symm
  rw [coordinateMeanCurvature_congr germ]
  exact minimal_surface_reparametrization (sY.of_le (by simp)) sf mn

/-- In the horizontal frame of an actual singular plaque a smooth inverse
disk on a filled leaf is a classical minimal graph everywhere on its domain. -/
theorem BlowdownRegularAtlas.filled_inverse_horizontal_disk_minimal_equation
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {x:E3} (reg:x∈L \ S) {o:E3} {r:ℝ} (Q:RawSingularCenteredGraph A o r) :
    letI:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
    letI:=(A.removableLeafChartCore finer regular reg).toChartedSpace
    letI:=A.removableLeaf_isManifold finer regular reg
    let P:=@RemovableLeafPoint.position (A.leaf x) S
    ∀ (H : ℂ → RemovableLeafPoint (A.leaf x) S) (V : Set ℂ), IsOpen V →
      (∀ z ∈ V, Q.basePoint (P (H z)) = z ∧ ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ H z) →
      let h := fun z => Q.localCoordinates (P (H z)) 2
      ∀ z ∈ V, ContDiffAt ℝ ∞ h z ∧ MinimalGraphEquation h z := by
  let _:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
  let _:=(A.removableLeafChartCore finer regular reg).toChartedSpace
  let _:=A.removableLeaf_isManifold finer regular reg
  let P:=@RemovableLeafPoint.position (A.leaf x) S
  let Y:=@RemovableLeafPoint.cartesian (A.leaf x) S
  obtain ⟨ysm,_,chart,mn⟩:=A.filled_leaf_minimal_data finer regular reg
  dsimp only
  intro H V op atH z hz
  let h := fun v => Q.localCoordinates (P (H v)) 2
  let T := Q.frame.symm
  let b := -T (WithLp.ofLp o)
  let Z := fun w => b + T ((Y ∘ H) w)
  have put (w : ℂ) : Z w = Q.localCoordinates (P (H w)) := by
    change -T (WithLp.ofLp o)+T (Y (H w))=T (Y (H w)-WithLp.ofLp o)
    rw [map_sub];abel
  have smooth : ContDiffAt ℝ ∞ Z z := contDiffAt_const.add
    (T.contDiff.contDiffAt.comp z (contMDiffAt_iff_contDiffAt.mp ((ysm (H z)).comp z (atH z hz).2)))
  have sh : ContDiffAt ℝ ∞ h z := by
    have eq : h=(fun w => Z w 2) := funext (fun w => congrFun (put w).symm 2)
    rw [eq]
    exact (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3 => ℝ) 2).contDiff.contDiffAt.comp z smooth
  refine ⟨sh,(euclideanGraph_zero_mean_curvature_iff (sh.of_le (by simp))).mp ?_⟩
  have gr : euclideanGraph h =ᶠ[𝓝 z] Z := by
    filter_upwards [op.mem_nhds hz] with w hw
    rw [put]
    have eq := (atH w hw).1
    funext i
    fin_cases i
    · exact (congrArg Complex.re eq).symm
    · exact (congrArg Complex.im eq).symm
    · rfl
  rw [coordinateMeanCurvature_congr gr]
  exact coordinate_minimal_orthogonal_affine T (fun v w => by
    simpa [T] using (Q.orthogonal (Q.frame.symm v) (Q.frame.symm w)).symm) b
    (zero_mean_curvature_after_lifting_parameter Y H (atH z hz).2 (chart _) (mn _))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.filled_inverse_horizontal_disk_minimal_equation
