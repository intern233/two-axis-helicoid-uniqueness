import TwoAxisHelicoid.PaperActualLeafChartedSpace
import TwoAxisHelicoid.ImmersionAtlas
import TwoAxisHelicoid.MaximalHarmonicImmersionChart

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold

variable {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (regular:x∈L\S)

def IntrinsicBlowdownLeaf.cartesian (q:IntrinsicBlowdownLeaf A x) : Fin 3→ℝ :=
  WithLp.ofLp q.position

/-- Every preferred leaf chart is a regular harmonic conformal chart
for the actual ambient coordinate map. -/
theorem BlowdownRegularAtlas.intrinsicLeaf_chart_geometry :
    letI := A.intrinsicLeafTopology regular
    letI := A.intrinsicLeafChartedSpace regular
    ∀ e∈atlas ℂ (IntrinsicBlowdownLeaf A x),
      RegularImmersionChart (IntrinsicBlowdownLeaf.cartesian A) e ∧
      HarmonicImmersionChart (IntrinsicBlowdownLeaf.cartesian A) e := by
  let _ := A.intrinsicLeafTopology regular
  let _ := A.intrinsicLeafChartedSpace regular
  intro e he
  obtain ⟨q,rfl⟩ := he
  let P := A.patches q.position (A.leaf_subset_regular regular q.mem_leaf)
  let c := Classical.choose (A.intrinsicLeaf_chart_at regular q)
  obtain ⟨r,_,rs,_,_,target,formula⟩ := Classical.choose_spec (A.intrinsicLeaf_chart_at regular q)
  let F := IntrinsicBlowdownLeaf.cartesian A (x:=x)
  have data (z:ℂ) (hz:z∈c.target) :
      z∈ball (0:ℂ) (1/4096:ℝ) ∧ (F ∘ c.symm)=ᶠ[𝓝 z] P.position := by
    have on : z∈ball (0:ℂ) r := target ▸ hz
    refine ⟨ball_subset_ball rs on,?_⟩
    filter_upwards [isOpen_ball.mem_nhds on] with w hw
    exact congrArg WithLp.ofLp (formula w hw)
  change RegularImmersionChart F c ∧ HarmonicImmersionChart F c
  constructor
  · intro z hz
    obtain ⟨inDom,germ⟩ := data z hz
    exact ⟨(P.analytic z inDom).contDiffAt.congr_of_eventuallyEq germ,germ.fderiv_eq (𝕜:=ℝ) ▸ P.regular z inDom⟩
  · intro z hz
    obtain ⟨inDom,germ⟩ := data z hz
    have hd := (P.analytic z inDom).differentiableAt
    refine ⟨?_,?_,?_⟩
    · intro j
      exact (harmonicAt_congr_nhds (germ.fun_comp (fun v:Fin 3→ℝ=>v j))).mpr
        ((P.harmonic z inDom).comp_CLM (ContinuousLinearMap.proj j))
    · apply (conformalCoordinateDerivatives_iff_dot (hd.congr_of_eventuallyEq germ)).mpr
      rw [germ.fderiv_eq (𝕜:=ℝ)]
      exact (conformalCoordinateDerivatives_iff_dot hd).mp (P.conformal z inDom)
    · rw [germ.fderiv_eq (𝕜:=ℝ)]
      exact P.regular z inDom

theorem BlowdownRegularAtlas.intrinsicLeaf_isManifold :
    letI := A.intrinsicLeafTopology regular
    letI := A.intrinsicLeafChartedSpace regular
    IsManifold 𝓘(ℝ,ℂ) ∞ (IntrinsicBlowdownLeaf A x) := by
  let _ := A.intrinsicLeafTopology regular
  let _ := A.intrinsicLeafChartedSpace regular
  apply isManifold_of_contDiffOn
  intro e f he hf z hz
  exact (regularImmersionChart_transition (A.intrinsicLeaf_chart_geometry regular e he).1
    (A.intrinsicLeaf_chart_geometry regular f hf).1 hz.1).contDiffWithinAt

end TwoAxisHelicoid.Paper
