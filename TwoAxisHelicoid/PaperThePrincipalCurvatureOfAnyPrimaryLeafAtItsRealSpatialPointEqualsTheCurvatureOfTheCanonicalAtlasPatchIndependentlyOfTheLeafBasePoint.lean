import TwoAxisHelicoid.PaperAtEveryRegularBlowdownPointTheTrueIntrinsicLeafPrincipalCurvatureDominatesTheFullLowerBoundAlongAnyConvergingOriginalMaterialSequence
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace

theorem primary_leaf_principal_curvature_is_the_canonical_spatial_patch_curvature_at_each_of_its_points
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    {y:E3}(yr:y∈L\S)(p:IntrinsicBlowdownLeaf A y):
    letI:=A.intrinsicLeafTopology yr
    letI:=A.intrinsicLeafChartedSpace yr
    surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian A) p =
      chartCurvatureScale (A.patches p.position (A.leaf_subset_regular yr p.mem_leaf)).position 0 := by
  let _:=A.intrinsicLeafTopology yr
  let _:=A.intrinsicLeafChartedSpace yr
  let e:=Classical.choose (A.intrinsicLeaf_chart_at yr p)
  obtain ⟨r,rp,_,_,center,_,form⟩:=Classical.choose_spec (A.intrinsicLeaf_chart_at yr p)
  let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=y)
  let Q:=A.patches p.position (A.leaf_subset_regular yr p.mem_leaf)
  have germ:(Y ∘ e.symm)=ᶠ[𝓝 (0:ℂ)] Q.position:=by
    filter_upwards [ball_mem_nhds (0:ℂ) rp] with z hz
    exact congrArg WithLp.ofLp (form z hz)
  change chartCurvatureScale (Y ∘ e.symm) (e p)=chartCurvatureScale Q.position 0
  rw [show e p=0 from center]
  simp only [chartCurvatureScale,chartGaussianCurvature,chartScalarSecondFundamentalForm,germ.fderiv_eq (𝕜:=ℝ),(germ.iteratedFDeriv (𝕜:=ℝ) 2).eq_of_nhds]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.primary_leaf_principal_curvature_is_the_canonical_spatial_patch_curvature_at_each_of_its_points
