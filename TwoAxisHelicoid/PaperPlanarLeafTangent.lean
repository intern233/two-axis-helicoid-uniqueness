import TwoAxisHelicoid.PaperBlowdownLaminationLeaves

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Topology RealInnerProductSpace

/-- Constancy of a height on the actual point-set leaf forces every
vector in its geometrically defined tangent plane to annihilate that
height. -/
theorem BlowdownRegularAtlas.leaf_tangent_of_constant_height
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (hx:x∈L\S)
    (T:E3→L[ℝ]ℝ) {d:ℝ} (flat:A.leaf x⊆{p:E3|T p=d}) :
    ∀ y∈A.leaf x,∀ v∈A.tangentPlane y,T (coordinateToEuclidean v)=0 := by
  intro y hy v hv
  have reg:=A.leaf_subset_regular hx hy
  let P:=A.patches y reg
  have zero:(0:ℂ)∈ball (0:ℂ) (1/4096):=mem_ball_self (by norm_num)
  obtain ⟨r,rp,_,_,one⟩:=A.leaf_contains_patch_nbhd hx hy P
  have plane:=A.tangentPlane_eq_of_patch reg P zero P.center
  rw [←plane] at hv
  obtain ⟨w,rfl⟩:=hv
  let T₀:=T.comp coordinateToEuclidean
  have germ:T₀ ∘ P.position=ᶠ[𝓝 0] fun _=>d:=by
    filter_upwards [ball_mem_nhds (0:ℂ) rp] with z hz
    exact flat (one z hz).1
  have same: T₀.comp (fderiv ℝ P.position 0) = 0 :=
    ((T₀.hasFDerivAt.comp 0 (P.analytic 0 zero).differentiableAt.hasFDerivAt).fderiv).symm.trans
      (germ.fderiv_eq.trans (fderiv_const_apply d))
  exact DFunLike.congr_fun same w

end TwoAxisHelicoid.Paper
