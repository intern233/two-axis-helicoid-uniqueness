import TwoAxisHelicoid.PaperConformalLeafProjectionNorm

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Every physical tangent vector to a regular leaf comes from
the differential of any harmonic immersed disk lying in that leaf. -/
theorem harmonic_leaf_disk_realizes_tangent_vectors
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ n in atTop,∀q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {x:E3}(reg:x∈L\S)(Z:ℂ→E3)(leaf:∀w∈complexUnitDisk,Z w∈A.leaf x)
    (geo:∀w∈complexUnitDisk,HarmonicAt Z w ∧ Injective (fderiv ℝ Z w)){w:ℂ}(hw:w∈complexUnitDisk):
    ∀u∈A.tangentPlane (Z w),∃v:ℂ,fderiv ℝ Z w v=coordinateToEuclidean u:=by
  let X:=surfaceCartesianEquiv ∘ Z
  have xs(t:ℂ)(ht:t∈complexUnitDisk):ContDiffAt ℝ ∞ X t:=by
    apply contDiffAt_pi.mpr
    intro j
    exact (_root_.HarmonicAt.analyticAt (((geo t ht).1.comp_CLM surfaceCartesianEquiv.toContinuousLinearMap).comp_CLM
      (ContinuousLinearMap.proj j))).contDiffAt
  have lx(t:ℂ)(ht:t∈complexUnitDisk):coordinateToEuclidean (X t)∈A.leaf x:=by
    simpa only [X,comp_apply,surfaceEuclidean_toCartesian] using leaf t ht
  let D:=fderiv ℝ Z w
  let T:=surfaceCartesianEquiv.toContinuousLinearMap.comp D
  have df:HasFDerivAt Z D w:=((geo _ hw).1.1.differentiableAt (by simp)).hasFDerivAt
  have dx:HasFDerivAt X T w:=surfaceCartesianEquiv.toContinuousLinearMap.hasFDerivAt.comp w df
  have inc:LinearMap.range T.toLinearMap≤A.tangentPlane (Z w):=by
    have t:=raw_regular_leaf_disk_tangent finer A regular reg X isOpen_ball xs lx hw
    change LinearMap.range (fderiv ℝ X w).toLinearMap≤A.tangentPlane (coordinateToEuclidean (X w)) at t
    simpa only [X,comp_apply,surfaceEuclidean_toCartesian,dx.fderiv] using t
  have ti:Injective T:=surfaceCartesianEquiv.injective.comp (geo _ hw).2
  have full:LinearMap.range T.toLinearMap=A.tangentPlane (Z w):=Submodule.eq_of_le_of_finrank_eq inc (by
    rw [LinearMap.finrank_range_of_inj ti,A.tangentPlane_finrank (A.leaf_subset_regular reg (leaf _ hw)),Complex.finrank_real_complex])
  intro u hu
  obtain ⟨v,vv⟩:=full ▸ hu
  refine ⟨v,?_⟩
  change surfaceCartesianEquiv (D v)=u at vv
  simpa only [surfaceEuclidean_toCartesian] using congrArg coordinateToEuclidean vv
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.harmonic_leaf_disk_realizes_tangent_vectors
