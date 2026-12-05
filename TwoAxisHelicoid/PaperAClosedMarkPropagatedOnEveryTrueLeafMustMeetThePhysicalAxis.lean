import TwoAxisHelicoid.PaperEveryFlatLevelWithASingleSingularityIsOneDensePuncturedLeaf
import TwoAxisHelicoid.PaperEveryMaterialLabelAboveAPlaneReachesTrueAxis
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Any marked position on the supporting raw lamination propagates to
some point of its actual axis. A plane transverse to the axis meets it
directly, while a parallel plane meets the central punctured leaf and the
mark then propagates along that leaf to the origin. -/
theorem a_material_mark_saturating_all_true_leaf_closures_must_meet_the_physical_axis
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S P:Set E3}(A:BlowdownRegularAtlas s a l S P)(zero:(0:E3)∈S)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈P,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉P,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {m:E3}(flat:IsFlatBlowdownPlane A m 0)(conf:∀z∈S,z=inner ℝ z m • m)
    (planes:∃n:E3,‖n‖=1 ∧ ∀x∈P\S,∃c:ℝ,{z:E3|inner ℝ n z=c}⊆closure (A.leaf x))
    {B:Set E3}(sample:(B∩P).Nonempty)(spread:∀x∈P\S,x∈B → closure (A.leaf x)⊆B):
    ∃t:ℝ,t • m∈B:=by
  obtain ⟨x,mark,supp⟩:=sample
  by_cases bad:x∈S
  · exact ⟨inner ℝ x m,conf x bad ▸ mark⟩
  have xr:x∈P\S:=⟨supp,bad⟩
  obtain ⟨n,nu,all⟩:=planes
  obtain ⟨c,plane⟩:=all x xr
  have inside:{z:E3|inner ℝ n z=c}⊆B:=plane.trans (spread x xr mark)
  by_cases tangent:inner ℝ n m=0
  · let y:=c • n
    have onPlane:inner ℝ n y=c:=by dsimp [y];rw [real_inner_smul_right,real_inner_self_eq_norm_sq,nu,one_pow,mul_one]
    have here:y∈B:=inside onPlane
    have center:inner ℝ y m=0:=by dsimp [y];rw [real_inner_smul_left,tangent,mul_zero]
    have oz:∀q∈S,inner ℝ q m=0 → q=(0:E3):=by intro q qs h;simpa only [h,zero_smul] using conf q qs
    have atZero:(0:E3)∈B:=by
      by_cases e:y=0
      · exact e ▸ here
      · obtain ⟨yr,_,_,cl⟩:=every_flat_level_with_one_singularity_is_one_dense_punctured_leaf finer A regular hits outside
          flat zero (inner_zero_left _) oz y center e
        exact spread y yr here cl
    exact ⟨0,by simpa only [zero_smul] using atZero⟩
  · let t:=c/(inner ℝ n m)
    refine ⟨t,inside ?_⟩
    change inner ℝ n (t • m)=c
    rw [real_inner_smul_right]
    exact div_mul_cancel₀ c tangent
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_material_mark_saturating_all_true_leaf_closures_must_meet_the_physical_axis

