import TwoAxisHelicoid.PaperChartNormalPullbackSign
import TwoAxisHelicoid.PaperActualLeafInducedMetric

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace Manifold
open scoped Topology ContDiff RealInnerProductSpace Manifold

/-- The actual regular leaf atlas and any smooth regular parametrization have the same tangent plane at each point, so their computed normals differ by a sign. -/
theorem BlowdownRegularAtlas.cover_chart_normal_at_center
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L \ S) :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := A.intrinsicLeaf_isManifold reg
    ∀ F:ℂ→IntrinsicBlowdownLeaf A x,∀ z:ℂ,
      ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z →
      let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
      Injective (fderiv ℝ Y z) →
      let q:=F z
      let v:=euclideanUnitChartNormal (A.patches q.position (A.leaf_subset_regular reg q.mem_leaf)).position 0
      euclideanUnitChartNormal Y z=v ∨ euclideanUnitChartNormal Y z= -v := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  dsimp only
  intro F z sf rx
  let q:=F z
  let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
  let P:=A.patches q.position (A.leaf_subset_regular reg q.mem_leaf)
  let e:=chartAt ℂ q
  obtain ⟨re,rep,res,qe,center,tar,coord⟩:=Classical.choose_spec (A.intrinsicLeaf_chart_at reg q)
  change q∈e.source at qe
  change e q=0 at center
  change e.target=ball 0 re at tar
  change ∀ w∈ball (0:ℂ) re,(e.symm w).position=coordinateToEuclidean (P.position w) at coord
  let g:=e ∘ F
  have mem:e∈IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ (IntrinsicBlowdownLeaf A x):=IsManifold.subset_maximalAtlas (chart_mem_atlas ℂ q)
  have dg:DifferentiableAt ℝ g z:=((contMDiffAt_of_mem_maximalAtlas mem qe).comp z sf).contDiffAt.differentiableAt (by simp)
  have g0:g z=0:=center
  have germ:Y=ᶠ[𝓝 z] P.position ∘ g:=by
    filter_upwards [sf.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds qe)] with w hw
    have rw0:g w∈ball 0 re:=tar ▸ (e.map_source hw)
    have h:=coord (g w) rw0
    change (e.symm (e (F w))).position=_ at h
    rw [e.left_inv hw] at h
    exact congrArg WithLp.ofLp h
  have in0:g z∈ball (0:ℂ) (1/4096):=by rw [g0];exact mem_ball_self (by norm_num)
  obtain ⟨ab,equ⟩:=actual_normal_sign_of_chart_factor germ dg (P.analytic _ in0).differentiableAt rx (P.regular _ in0)
  rw [g0] at ab equ
  rcases abs_choice (⟪euclideanUnitChartNormal Y z,euclideanUnitChartNormal P.position 0⟫:ℝ) with h|h
  · left
    rw [←h,ab,one_smul] at equ
    exact equ
  · right
    have e0:⟪euclideanUnitChartNormal Y z,euclideanUnitChartNormal P.position 0⟫= -1:=by linarith only [h,ab]
    rw [e0,neg_one_smul] at equ;exact equ

end TwoAxisHelicoid.Paper
